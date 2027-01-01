#!/bin/bash
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD/.lake/tmp" LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p "$TMPDIR"
case "${1:---main}" in
  --lemmas) default_fresh=0 ;;
  --main) default_fresh=1 ;;
  *) echo 'usage: ./check.sh [--lemmas|--main]' >&2; exit 2 ;;
esac

lake build ErdosCount
lake env lean -DwarningAsError=true Goal.lean
lake env lean -DwarningAsError=true Audit.lean
"${PYTHON:-python3}" -B checks/reflection.py
if [ "${FRESH:-$default_fresh}" = 1 ]; then
  lake env leanchecker --fresh -v ErdosCount
  echo 'Replayed ErdosCount and all its imports in a fresh environment.'
else
  lake env "${PYTHON:-python3}" -B checks/replay.py
fi
