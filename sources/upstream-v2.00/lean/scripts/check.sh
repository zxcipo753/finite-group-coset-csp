#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
export LEAN_NUM_THREADS=1
export PATH="$HOME/.elan/bin:$PATH"
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    lake exe cache get
fi
lake build CosetCSP
python3 scripts/audit.py
