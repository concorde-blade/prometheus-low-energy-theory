#!/bin/bash
# Run in an isolated output directory; never overwrite the frozen paper.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
build="$root/work/paper"
mkdir -p "$build" "$root/work/tmp"
export TMPDIR="$root/work/tmp"
cp "$root"/paper/*.tex "$root"/paper/*.bib "$root"/paper/chain.pdf "$build/"
cd "$build"
# The credited entry points share all mathematical sources with the archive.
for doc in main supplement preprint preprint-supplement; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode "$doc" > "$doc-pass1.log"
  bibtex "$doc" > "$doc-bib.log"
  for pass in 2 3; do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode "$doc" > "$doc-pass$pass.log"
  done
  if grep -Ei 'Overfull|Missing character|undefined|multiply defined' "$doc.log"; then exit 1; fi
  printf 'Built work/paper/%s.pdf\n' "$doc"
done

# Optional stand-alone copy of Eq. (3); the overview itself uses native math.
cp "$root/figures/dressed-energy.tex" .
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode dressed-energy.tex > dressed-energy-pass1.log
if command -v pdftocairo >/dev/null; then
  pdftocairo -png -singlefile -r 600 dressed-energy.pdf dressed-energy
fi

# Current reading revision. Keep the earlier R2 entry points above intact.
mkdir -p "$build/m41"
cp "$root"/paper/m41/*.tex "$root"/paper/m41/*.bib "$root"/paper/m41/chain.pdf "$build/m41/"
cd "$build/m41"
for doc in main supplement; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode "$doc" > "$doc-pass1.log"
  bibtex "$doc" > "$doc-bib.log"
  for pass in 2 3; do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode "$doc" > "$doc-pass$pass.log"
  done
  if grep -Ei 'Overfull|Missing character|undefined|multiply defined' "$doc.log"; then exit 1; fi
  printf 'Built work/paper/m41/%s.pdf\n' "$doc"
done
