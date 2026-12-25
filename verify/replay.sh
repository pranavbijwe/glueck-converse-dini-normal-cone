#!/usr/bin/env bash
# One-command replay: Lean 4 compile + strict audit, then exact Fraction verifier.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== Lean 4 compile =="
lean lean/GlueckConverseDini.lean

echo "== Lean 4 strict audit =="
python3 verify/audit_lean.py lean/GlueckConverseDini.lean --strict-warnings --require-autoimplicit-false

echo "== Exact Python verifier =="
python3 verify/verify_glueck.py

echo "ALL REPLAY CHECKS PASSED"
