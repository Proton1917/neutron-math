#!/bin/bash
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD/.lake/tmp" LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p "$TMPDIR"

lake --wfail build Intervals
lake env lean -DwarningAsError=true Audit.lean
"${PYTHON:-python3}" -B checks/variance.py
lake env leanchecker --fresh -v Intervals
printf '%s\n' '已重放 Intervals 模块及其依赖。'
