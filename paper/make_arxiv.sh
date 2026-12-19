#!/usr/bin/env bash
# Builds paper/arxiv.tar.gz: main.tex plus the generated main.bbl (arXiv does not run BibTeX on
# references.bib reliably, so the processed bibliography is shipped instead).
# Usage: paper/make_arxiv.sh        (needs tectonic)
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
tectonic --keep-intermediates --outdir "$tmp" main.tex >"$tmp/build.log" 2>&1 \
  || { cat "$tmp/build.log"; exit 1; }
mkdir "$tmp/bundle"
cp main.tex "$tmp/bundle/main.tex"
cp "$tmp/main.bbl" "$tmp/bundle/main.bbl"
COPYFILE_DISABLE=1 tar -czf arxiv.tar.gz -C "$tmp/bundle" main.tex main.bbl
echo "wrote paper/arxiv.tar.gz:"
tar -tzf arxiv.tar.gz
