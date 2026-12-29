#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
(cd .. && sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS)
python3 -B scripts/check_declarations.py --test
if [[ ${1-} == --test ]]; then
  exit 0
fi
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean ]]; then
  lake exe cache get
fi
lake --no-cache build
python3 -B scripts/check_declarations.py
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
lake --no-cache comparator --config=comparator.json "$@"
echo 'PASS Stein'
