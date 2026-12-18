#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
mkdir -p logs/extended
export LEAN_PATH=.lake/build/lib/lean
{
  lean --version
  lean -j2 -t 0 --run checks/extended/Dependencies.lean
} 2>&1 | tee logs/extended/dependencies.log
