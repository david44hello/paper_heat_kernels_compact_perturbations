#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
lake build Heat RegistrySolution
python3 scripts/audit.py
lake --no-cache comparator --config=comparator.json
printf '%s\n' 'ALL CHECKS PASSED'
