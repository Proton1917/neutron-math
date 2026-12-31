#!/bin/bash
# 从标准 Lake 入口构建，再由空环境重放主模块及其依赖。
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD/.lake/tmp"
mkdir -p "$TMPDIR"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

lake --wfail build Ross
lake env lean -DwarningAsError=true Audit.lean
python3 -B checks/constants.py
lake env leanchecker --fresh -v Ross
printf '%s\n' 'Ross 模块及其依赖已通过内核重放。'
