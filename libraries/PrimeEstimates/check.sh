#!/bin/bash
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD/.lake/tmp" LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p "$TMPDIR"
lake build PrimeEstimates
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh -v PrimeEstimates
printf '%s\n' 'Replayed PrimeEstimates and its imports in a fresh environment.'
