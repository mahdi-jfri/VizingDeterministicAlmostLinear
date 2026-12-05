#!/bin/sh
# Build the corrected copy of the paper: runs pdflatex and bibtex in build/, reports errors,
# undefined references and multiply defined labels, and copies the PDF to
# vizing-deterministic-almost-linear-corrected.pdf.
cd "$(dirname "$0")" || exit 1
mkdir -p build
run() { pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build deterministic.tex > build/stdout.txt 2>&1; }
run || { echo "pdflatex failed, see build/deterministic.log"; exit 1; }
(cp bibliography.bib build/ && cd build && bibtex deterministic > bibtex.txt 2>&1)
run && run || { echo "pdflatex failed, see build/deterministic.log"; exit 1; }
ok=1
if grep -n '^!' build/deterministic.log; then ok=0; fi
if grep -n -E 'Reference .* undefined|There were undefined references' build/deterministic.log; then ok=0; fi
if grep -n -E 'multiply defined' build/deterministic.log; then ok=0; fi
if grep -n 'FIXKIND MISSING' build/deterministic.log; then ok=0; fi
[ -f build/deterministic.pdf ] || ok=0
if [ $ok -eq 0 ]; then echo "errors, see build/deterministic.log"; exit 1; fi
cp build/deterministic.pdf vizing-deterministic-almost-linear-corrected.pdf
echo "vizing-deterministic-almost-linear-corrected.pdf: $(pdfinfo vizing-deterministic-almost-linear-corrected.pdf 2>/dev/null | sed -n 's/^Pages: *//p') pages"
