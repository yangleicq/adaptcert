#!/usr/bin/env python3
"""Reproducible ClinicalTrials.gov screen behind the published-trial part of the evaluation.

Stages (each reported in funnel.json):
  1. Registry search: every page of eight ClinicalTrials.gov API v2 queries (query.term, i.e.
     all registry fields), restricted to studies with a posted protocol or SAP.
  2. Phase: keep studies whose phase list contains Phase 2 or Phase 3 (incl. 1/2 and 2/3).
  3. Documents: download every posted document flagged as a protocol or SAP and extract its text
     with PyMuPDF. Scanned PDFs without a text layer are counted and, with --ocr, recognized by
     macOS Vision (ocr.swift); documents still without text are listed.
  4. Full text: keep studies whose documents match at least one method pattern in TERMS.
The candidates (candidates.csv, with a context snippet per matched pattern) are then reviewed by
hand; the decisions and reasons are in review.csv, which this script does not write. The
Phase 2/3 studies and documents screened in stage 3 are listed in primary_studies.csv, which
screen_expand.py uses to exclude everything this screen already examined.

Usage: examples/screen/screen_ctgov.py [--cache DIR] [--ocr]   (PDFs and text go to the cache,
~10 GB; --ocr compiles ocr.swift with swiftc on first use)
"""
import argparse
import concurrent.futures as cf
import csv
import datetime
import json
import os
import re
import subprocess
import tempfile
import threading
import urllib.parse
import urllib.request

import fitz  # PyMuPDF

API = "https://clinicaltrials.gov/api/v2/studies"
DOCS = "https://cdn.clinicaltrials.gov/large-docs/{tail}/{nct}/{fn}"
QUERIES = ["sample size re-estimation", "adaptive seamless", "adaptive enrichment",
           "inverse normal", "combination test", "two-stage adaptive", "promising zone",
           "interim treatment selection"]
PHASES = {"PHASE2", "PHASE3"}
# Named combination-test / conditional-error methods for confirmatory adaptive designs.
TERMS = {
    "inverse normal": r"inverse[\s\-]*normal",
    "combination test/function": r"combination\s+(tests?|functions?)\b",
    "Bauer-Koehne": r"bauer\W{0,5}(and\s+|&\s*)?k(ö|oe|o)hne",
    "Lehmacher": r"lehmacher",
    "Cui-Hung-Wang": r"\bcui\W{0,20}(l\.?\W{0,5})?hung\b",
    "conditional error": r"conditional\s+error",
    "Mueller-Schaefer": r"m(ü|ue|u)ller\W{0,5}(and\s+|&\s*)?sch(ä|ae|a)fer",
    "Jenkins-Stone-Jennison": r"jenkins\W{0,20}(stone|jennison)",
    "promising zone": r"promising[\s\-]+zone",
}
UA = {"User-Agent": "adaptcert-screen/1.0"}
MIN_TEXT = 200  # characters; below this a document counts as having no text layer
RENDER = threading.Lock()  # PyMuPDF is not thread-safe; only the OCR subprocesses run in parallel


def ocr_text(pdf, ocr_bin):
    """Text of a scanned PDF via the Vision helper, cached next to the PDF."""
    out = pdf[:-4] + ".ocr.txt"
    if not os.path.exists(out):
        with tempfile.TemporaryDirectory() as tmp:
            pngs = []
            with RENDER, fitz.open(pdf) as doc:
                for i, page in enumerate(doc):
                    pngs.append(os.path.join(tmp, f"p{i:04d}.png"))
                    page.get_pixmap(dpi=150).save(pngs[-1])
            text = subprocess.run([ocr_bin, *pngs], capture_output=True, text=True,
                                  check=True).stdout
        with open(out, "w") as f:
            f.write(text)
    with open(out) as f:
        return f.read()


def get_json(params):
    url = API + "?" + urllib.parse.urlencode(params)
    with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=120) as r:
        return json.load(r)


def search(q):
    base = {"query.term": q, "aggFilters": "docs:prot,docs:sap",
            "fields": "NCTId,BriefTitle,Phase,LargeDocumentModule", "pageSize": "1000",
            "countTotal": "true"}
    studies, token, total = [], None, None
    while True:
        d = get_json(dict(base, **({"pageToken": token} if token else {})))
        total = d.get("totalCount", total)
        studies += d.get("studies", [])
        token = d.get("nextPageToken")
        if not token:
            break
    if len(studies) != total:
        raise SystemExit(f"query {q!r}: retrieved {len(studies)} of {total}")
    return studies


def phases(s):
    return s["protocolSection"].get("designModule", {}).get("phases", []) or []


def prot_sap_docs(s):
    docs = s.get("documentSection", {}).get("largeDocumentModule", {}).get("largeDocs", [])
    return [d for d in docs if d.get("hasProtocol") or d.get("hasSap")]


def fetch_text(job):
    nct, fn, cache = job
    pdf = os.path.join(cache, f"{nct}_{fn}")
    txt = pdf[:-4] + ".txt"
    if not os.path.exists(txt):
        if not os.path.exists(pdf):
            url = DOCS.format(tail=nct[-2:], nct=nct, fn=fn)
            try:
                with urllib.request.urlopen(urllib.request.Request(url, headers=UA),
                                            timeout=300) as r:
                    data = r.read()
            except Exception as e:  # recorded in funnel.json, never silently dropped
                return nct, fn, None, f"download: {e}"
            with open(pdf, "wb") as f:
                f.write(data)
        try:
            with fitz.open(pdf) as doc:
                text = "\n".join(p.get_text() for p in doc)
        except Exception as e:
            return nct, fn, None, f"extract: {e}"
        with open(txt, "w") as f:
            f.write(text)
    with open(txt) as f:
        return nct, fn, f.read(), None


def ocr_scanned(texts, scanned, cache, here):
    """OCR the scanned documents, appending their text; returns those still without text."""
    ocr_bin = os.path.join(cache, "ocr")
    if not os.path.exists(ocr_bin):
        subprocess.run(["swiftc", "-O", os.path.join(here, "ocr.swift"), "-o", ocr_bin],
                       check=True)
    with cf.ThreadPoolExecutor(8) as ex:
        ocred = list(ex.map(lambda j: ocr_text(os.path.join(cache, f"{j[0]}_{j[1]}"), ocr_bin),
                            scanned))
    empty = []
    for (nct, fn), text in zip(scanned, ocred):
        texts[nct].append(text)
        if len(text.strip()) < MIN_TEXT:
            empty.append((nct, fn))
    return empty


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cache", default="/tmp/adaptcert-screen")
    ap.add_argument("--ocr", action="store_true", help="OCR scanned documents (macOS only)")
    args = ap.parse_args()
    here = os.path.dirname(os.path.abspath(__file__))
    os.makedirs(args.cache, exist_ok=True)
    funnel = {"date": datetime.date.today().isoformat(), "queries": {}}

    # 1. registry search
    studies = {}
    for q in QUERIES:
        res = search(q)
        funnel["queries"][q] = len(res)
        for s in res:
            nct = s["protocolSection"]["identificationModule"]["nctId"]
            studies.setdefault(nct, s)
    funnel["unique_studies"] = len(studies)

    # 2. phase
    def phase_key(s):
        return "/".join(sorted(phases(s))) or "not given"
    kept = {k: s for k, s in studies.items() if PHASES & set(phases(s))}
    funnel["phase_kept"] = len(kept)
    by = {}
    for k, s in studies.items():
        by.setdefault("kept" if k in kept else "excluded", {}).setdefault(phase_key(s), 0)
        by["kept" if k in kept else "excluded"][phase_key(s)] += 1
    funnel["phase_breakdown"] = by

    # 3. documents
    jobs = [(k, d["filename"], args.cache) for k, s in kept.items() for d in prot_sap_docs(s)]
    funnel["documents"] = len(jobs)
    with open(os.path.join(here, "primary_studies.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["nct", "document"])
        w.writerows(sorted((k, fn) for k, fn, _ in jobs))
    texts, failures, scanned = {}, [], []
    with cf.ThreadPoolExecutor(16) as ex:
        for nct, fn, text, err in ex.map(fetch_text, jobs):
            if err:
                failures.append(f"{nct}/{fn}: {err}")
                continue
            if len(text.strip()) < MIN_TEXT:
                scanned.append((nct, fn))
            texts.setdefault(nct, []).append(text)
    funnel["document_failures"] = failures
    funnel["documents_scanned"] = [f"{n}/{fn}" for n, fn in scanned]
    empty = ocr_scanned(texts, scanned, args.cache, here) if args.ocr and scanned else scanned
    funnel["documents_without_text"] = [f"{n}/{fn}" for n, fn in empty]

    # 4. full text
    rows = []
    for nct in sorted(texts):
        t = re.sub(r"\s+", " ", " ".join(texts[nct]))
        hits = {}
        for name, pat in TERMS.items():
            ms = list(re.finditer(pat, t, re.I))
            if ms:
                m = ms[0]
                hits[name] = (len(ms), t[max(0, m.start() - 150):m.end() + 150])
        if hits:
            s = kept[nct]["protocolSection"]
            rows.append([nct, s["identificationModule"]["briefTitle"], phase_key(kept[nct]),
                         "; ".join(f"{k} x{v[0]}" for k, v in hits.items()),
                         " || ".join(f"[{k}] {v[1]}" for k, v in hits.items())])
    funnel["fulltext_candidates"] = len(rows)
    with open(os.path.join(here, "candidates.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["nct", "title", "phases", "matched_terms", "first_match_context"])
        w.writerows(rows)
    with open(os.path.join(here, "funnel.json"), "w") as f:
        json.dump(funnel, f, indent=1)
        f.write("\n")
    lists = ("document_failures", "documents_scanned", "documents_without_text")
    print(json.dumps({k: v for k, v in funnel.items() if k not in lists}, indent=1))
    print({k: len(funnel[k]) for k in lists})


if __name__ == "__main__":
    main()
