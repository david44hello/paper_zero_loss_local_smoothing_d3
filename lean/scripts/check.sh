#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if [[ ${1:-} == --test ]]; then
    python3 -B scripts/check_targets.py --test
    exit
fi
if [[ ! -e .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    lake exe cache get
fi
# Comparator launches nanoda by name. Elan exposes the toolchain through shims.
toolchain=$(lean --print-prefix)
export PATH="$toolchain/bin:$PATH"
lake --no-cache build ZeroLossLocalSmoothing RegistrySolution RegistryChallenge
log=$(mktemp)
trap 'unlink "$log"' EXIT
lake env lean PrintAxioms.lean | tee "$log"
python3 -B scripts/check_targets.py "$log"
lake --no-cache comparator --config=comparator.json
echo 'All eleven statements checked.'
