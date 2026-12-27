#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/verify.py
lake build
log="$(mktemp)"
lake env lean AxiomAudit.lean > "$log"
python3 scripts/verify.py --axiom-log "$log"
