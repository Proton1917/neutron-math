#!/bin/bash
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD/.lake/tmp" LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p "$TMPDIR"

lake --wfail build Chen
lake env lean -DwarningAsError=true Audit.lean
"${PYTHON:-python3}" -B checks/weights.py
lake env leanchecker --fresh -v Chen
printf '%s\n' '已重放 Chen 模块及其依赖。'
