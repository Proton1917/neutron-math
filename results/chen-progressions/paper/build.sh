#!/bin/bash
set -eu
cd "$(dirname "$0")"
work="$(cd .. && pwd)/.lake/tmp/paper"
mkdir -p "$work"
export TMPDIR="$work" TEXMFVAR="$work/texmf-var" TEXMFCONFIG="$work/texmf-config"
export TEXINPUTS="$work:${TEXINPUTS:-}:"
export PYTHONDONTWRITEBYTECODE=1
"${PYTHON:-python3}" -B figure.py "$work/figure.pdf"
for name in paper paper_zh; do
  for pass in 1 2 3; do
    xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error \
      -output-directory="$work" "$name.tex" > "$work/$name.build.log" || {
        tail -40 "$work/$name.build.log"
        exit 1
      }
  done
  if grep -E 'Missing character|undefined references|multiply defined|Overfull .hbox|Overfull .vbox' "$work/$name.log"; then
    exit 1
  fi
done
cp "$work/paper.pdf" "$work/paper_zh.pdf" ..
