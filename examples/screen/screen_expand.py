#!/usr/bin/env python3
"""Complementary screen addressing two coverage gaps of examples/screen/screen_ctgov.py:

  A. Broader ClinicalTrials.gov registry queries not in the original 8 queries
     (e.g. "adaptive design", "sample size adjustment", "conditional power", "seamless").
  B. Systematic EuropePMC literature sweep for confirmatory adaptive trial papers citing
     named combination/CEP methods or adaptive enrichment/seamless Phase II/III with NCT IDs,
     followed by ClinicalTrials.gov document lookup (catching trials whose registry record
     never mentions any adaptive keyword, plus published design papers without posted PDFs).

Every study the primary screen already examined (primary_studies.csv, written by
screen_ctgov.py) is excluded, so the two screens count disjoint sets of studies and documents.
Run screen_ctgov.py first, with the same --cache.

Writes (without modifying the original screen's files):
  - examples/screen/expand_funnel.json
  - examples/screen/expand_candidates.csv   (new CT.gov PDF full-text hits)
  - examples/screen/expand_lit_papers.csv   (Phase 2/3 literature trials lacking posted PDFs)

Usage: examples/screen/screen_expand.py [--cache DIR] [--ocr]
"""
import argparse
import concurrent.futures as cf
import csv
import datetime
import json
import os
import re
import urllib.parse
import urllib.request

from screen_ctgov import (API, MIN_TEXT, PHASES, TERMS, fetch_text, ocr_scanned, phases,
                          prot_sap_docs, search)

EPMC = "https://www.ebi.ac.uk/europepmc/webservices/rest/search"
UA = {"User-Agent": "adaptcert-expand/1.0"}

BROAD_QUERIES = [
    "adaptive design",
    "sample size reassessment",
    "sample size adjustment",
    "unblinded interim",
    "conditional power",
    "seamless",
    "Bauer",
]

LIT_QUERIES = [
    'NCT0* AND ("inverse normal" OR "Cui-Hung-Wang" OR "Lehmacher" OR "Bauer-Kohne" OR "Bauer-Köhne" OR "Muller-Schafer" OR "Müller-Schäfer") AND ("phase 3" OR "phase III" OR "phase II/III" OR "phase 2/3")',
    'NCT0* AND ("adaptive enrichment" OR "seamless phase II/III" OR "seamless phase 2/3" OR "promising zone") AND ("protocol" OR "design")',
]

KNOWN_LIT_NCTS = {"NCT04271475", "NCT02979899", "NCT01191801"}  # MACiTEPH, TAPPAS, VALOR


def get_json(url, timeout=45):
    with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=timeout) as r:
        return json.load(r)


def search_epmc(q):
    papers, cursor = [], "*"
    while True:
        params = {
            "query": q,
            "format": "json",
            "resultType": "lite",
            "pageSize": "250",
            "cursorMark": cursor,
        }
        d = get_json(EPMC + "?" + urllib.parse.urlencode(params), timeout=30)
        batch = d.get("resultList", {}).get("result", [])
        papers.extend(batch)
        print(f"  epmc fetched {len(papers)}/{d.get('hitCount')}", flush=True)
        nxt = d.get("nextCursorMark")
        if not nxt or nxt == cursor or not batch or len(papers) >= 1000:
            break
        cursor = nxt
    return papers


def fetch_pubmed_ncts(pmids):
    """Fetch XML abstracts + databank NCT accessions from NCBI PubMed E-utilities."""
    out = {}
    pmid_list = sorted(set(pmids))
    for i in range(0, len(pmid_list), 100):
        chunk = pmid_list[i : i + 100]
        url = (
            "https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?"
            + urllib.parse.urlencode({"db": "pubmed", "id": ",".join(chunk), "retmode": "xml"})
        )
        with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=30) as r:
            xml = r.read().decode("utf-8", errors="replace")
        for art in xml.split("<PubmedArticle>")[1:]:
            m = re.search(r"<PMID[^>]*>(\d+)</PMID>", art)
            if not m:
                continue
            ncts = set(re.findall(r"\bNCT\d{8}\b", art))
            if ncts:
                out[m.group(1)] = ncts
    return out


def lookup_ncts_ctgov(ncts):
    out = {}
    nct_list = sorted(ncts)
    for i in range(0, len(nct_list), 50):
        chunk = nct_list[i : i + 50]
        params = {
            "filter.ids": ",".join(chunk),
            "fields": "NCTId,BriefTitle,Phase,LargeDocumentModule",
            "pageSize": "100",
        }
        d = get_json(API + "?" + urllib.parse.urlencode(params))
        for s in d.get("studies", []):
            nct = s["protocolSection"]["identificationModule"]["nctId"]
            out[nct] = s
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cache", default="/tmp/adaptcert-screen")
    ap.add_argument("--ocr", action="store_true", help="OCR scanned documents (macOS only)")
    args = ap.parse_args()
    here = os.path.dirname(os.path.abspath(__file__))
    os.makedirs(args.cache, exist_ok=True)

    # Every study the primary screen examined (all Phase 2/3 studies with documents).
    with open(os.path.join(here, "primary_studies.csv")) as f:
        primary = {row["nct"] for row in csv.DictReader(f)}

    funnel = {"date": datetime.date.today().isoformat(), "broad_ctgov": {}, "literature_epmc": {}}

    # --- Pool A: Broader ClinicalTrials.gov queries ---
    broad_studies = {}
    q_counts = {}
    for q in BROAD_QUERIES:
        res = search(q)
        q_counts[q] = len(res)
        for s in res:
            nct = s["protocolSection"]["identificationModule"]["nctId"]
            broad_studies.setdefault(nct, s)
    broad_phase = {k: s for k, s in broad_studies.items() if PHASES & set(phases(s))}
    funnel["broad_ctgov"] = {
        "queries": q_counts,
        "unique_studies": len(broad_studies),
        "phase_kept": len(broad_phase),
    }

    print("Phase 2/3 broad CT.gov:", len(broad_phase), flush=True)

    # --- Pool B: EuropePMC systematic literature sweep ---
    epmc_papers = {}
    lit_q_counts = {}
    for idx, q in enumerate(LIT_QUERIES, 1):
        res = search_epmc(q)
        lit_q_counts[f"q{idx}"] = len(res)
        for p in res:
            pid = p.get("pmid") or p.get("pmcid") or p.get("id")
            if pid:
                epmc_papers.setdefault(pid, p)

    pmids = [str(p["pmid"]) for p in epmc_papers.values() if p.get("pmid")]
    pmid_ncts = fetch_pubmed_ncts(pmids)
    nct_to_papers = {}
    for pid, p in epmc_papers.items():
        found = set(re.findall(r"\bNCT\d{8}\b", str(p.get("title", ""))))
        if p.get("pmid") and str(p["pmid"]) in pmid_ncts:
            found |= pmid_ncts[str(p["pmid"])]
        for nct in found:
            nct_to_papers.setdefault(nct, []).append(
                {
                    "id": pid,
                    "year": p.get("pubYear", ""),
                    "journal": p.get("journalTitle", ""),
                    "title": p.get("title", ""),
                }
            )

    lit_ctgov = lookup_ncts_ctgov(nct_to_papers.keys())
    lit_phase_with_docs = {
        k: s for k, s in lit_ctgov.items() if (PHASES & set(phases(s))) and prot_sap_docs(s)
    }
    funnel["literature_epmc"] = {
        "queries": lit_q_counts,
        "unique_papers": len(epmc_papers),
        "unique_ncts_extracted": len(nct_to_papers),
        "ncts_not_in_registry": sorted(set(nct_to_papers) - set(lit_ctgov)),
        "ncts_phase23_with_docs": len(lit_phase_with_docs),
    }

    print("EPMC NCTs with Phase 2/3 docs:", len(lit_phase_with_docs), flush=True)

    # Combine all Phase 2/3 studies with docs from both pools, excluding the primary screen
    combined = {}
    source_tag = {}
    for nct, s in broad_phase.items():
        if prot_sap_docs(s):
            combined[nct] = s
            source_tag.setdefault(nct, []).append("broad_ctgov")
    for nct, s in lit_phase_with_docs.items():
        combined[nct] = s
        source_tag.setdefault(nct, []).append("literature_epmc")
    funnel["combined_studies_with_docs"] = len(combined)
    funnel["already_in_primary_screen"] = len(set(combined) & primary)

    to_screen = {k: s for k, s in combined.items() if k not in primary}
    jobs = [(k, d["filename"], args.cache) for k, s in to_screen.items() for d in prot_sap_docs(s)]
    funnel["combined_new_studies_with_docs"] = len(to_screen)
    funnel["combined_documents"] = len(jobs)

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

    # Full-text match
    def phase_key(s):
        return "/".join(sorted(phases(s))) or "not given"

    rows = []
    for nct in sorted(texts):
        t = re.sub(r"\s+", " ", " ".join(texts[nct]))
        hits = {}
        for name, pat in TERMS.items():
            ms = list(re.finditer(pat, t, re.I))
            if ms:
                m = ms[0]
                hits[name] = (len(ms), t[max(0, m.start() - 150) : m.end() + 150])
        if hits:
            s = to_screen[nct]["protocolSection"]
            rows.append(
                [
                    nct,
                    "+".join(source_tag[nct]),
                    "known_lit" if nct in KNOWN_LIT_NCTS else "new",
                    s["identificationModule"]["briefTitle"],
                    phase_key(to_screen[nct]),
                    "; ".join(f"{k} x{v[0]}" for k, v in hits.items()),
                    " || ".join(f"[{k}] {v[1]}" for k, v in hits.items()),
                ]
            )
    funnel["new_fulltext_candidates"] = len(rows)

    with open(os.path.join(here, "expand_candidates.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["nct", "source", "status", "title", "phases", "matched_terms", "first_match_context"])
        w.writerows(rows)

    # Phase 2/3 literature trials without posted protocol/SAP PDFs (registry record required)
    lit_nodoc_rows = []
    for nct in sorted(nct_to_papers):
        s = lit_ctgov.get(nct)
        if s is None or nct in primary or nct in KNOWN_LIT_NCTS or nct in lit_phase_with_docs:
            continue
        if not (PHASES & set(phases(s))):
            continue
        p0 = nct_to_papers[nct][0]
        lit_nodoc_rows.append(
            [nct, phase_key(s), len(nct_to_papers[nct]), p0["year"], p0["journal"], p0["title"]]
        )
    funnel["lit_phase23_without_docs"] = len(lit_nodoc_rows)
    with open(os.path.join(here, "expand_lit_papers.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["nct", "phases", "n_papers", "year", "journal", "sample_title"])
        w.writerows(lit_nodoc_rows)

    with open(os.path.join(here, "expand_funnel.json"), "w") as f:
        json.dump(funnel, f, indent=1)
        f.write("\n")

    lists = ("document_failures", "documents_scanned", "documents_without_text")
    print(json.dumps({k: v for k, v in funnel.items() if k not in lists}, indent=1))
    print({k: len(funnel[k]) for k in lists})


if __name__ == "__main__":
    main()
