#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p results
exec > >(tee results/verification.log) 2>&1
rm -f results/axiom_audit.json results/axioms.log results/build_status.json
trap 'rc=$?; printf "{\"exit_code\":%s,\"full_manuscript_verified\":false}\n" "$rc" > results/build_status.json' EXIT
python3 scripts/coverage.py
python3 scripts/audit.py
command -v lake >/dev/null || { echo 'Lake missing: run bootstrap.sh for first setup.'; exit 2; }
if [[ ! -f lake-manifest.json ]]; then lake update; fi
if [[ "${FETCH_CACHE:-0}" == 1 ]]; then lake exe cache get; fi
lake env lean --version
lake build
lake env lean Audit/Axioms.lean | tee results/axioms.log
python3 scripts/audit.py results/axioms.log
printf '%s\n' 'BUILD AND AXIOM AUDIT PASS: implemented declarations only. Full manuscript coverage remains open.'
