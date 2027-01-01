#!/bin/bash
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD/.lake/tmp" LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p "$TMPDIR"

lake build LargeFactors
lake env lean -DwarningAsError=true LargeFactors.lean
lake env lean -DwarningAsError=true Audit.lean
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
"${PYTHON:-python3}" -B checks/certificate.py
lake env leanchecker --fresh -v LargeFactors
printf '%s\n' '已重放 LargeFactors 模块及其依赖。'
