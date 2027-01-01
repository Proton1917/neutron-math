#!/bin/bash
set -eu
cd "$(dirname "$0")"
work="$(cd .. && pwd)/.lake/tmp/paper"
mkdir -p "$work"
export TMPDIR="$work" TEXMFVAR="$work/texmf-var" TEXMFCONFIG="$work/texmf-config"
export TEXINPUTS="$work:${TEXINPUTS:-}:"
export PYTHONDONTWRITEBYTECODE=1
if [ -f figure.py ]; then
  "${PYTHON:-python3}" -B figure.py "$work/figure.pdf"
fi
for pass in 1 2 3; do
  xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error \
    -output-directory="$work" paper.tex > "$work/run.log" || { tail -45 "$work/run.log"; exit 1; }
done
if grep -E 'Missing character|undefined references|multiply defined|Overfull .hbox|Overfull .vbox' "$work/paper.log"; then
  exit 1
fi
cp "$work/paper.pdf" ../paper.pdf
