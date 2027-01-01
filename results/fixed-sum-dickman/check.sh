#!/bin/bash
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD/.lake/tmp" LEAN_NUM_THREADS=2
mkdir -p "$TMPDIR"
mode=${1:---main}
case "$mode" in
  --lemmas|--main) ;;
  *) echo 'usage: ./check.sh [--lemmas|--main]' >&2; exit 2 ;;
esac

lake --wfail build PrescribedSum
lake env lean -DwarningAsError=true Audit.lean
python3 -B checks/reflection.py
if [ "${FRESH:-0}" = 1 ]; then
  lake env leanchecker --fresh -v PrescribedSum
else
  lake env python3 -B checks/replay.py
fi
if [ "$mode" = "--lemmas" ]; then
  echo '已核验局部定理及归约。此模式仅检查已实现的声明。'
  exit 0
fi
lake env lean -DwarningAsError=true Goal.lean > "$TMPDIR/goal.log" || { cat "$TMPDIR/goal.log"; exit 1; }
cat "$TMPDIR/goal.log"
grep -Fxq "CLOSED FixedSum.joint_law" "$TMPDIR/goal.log" || exit 3
