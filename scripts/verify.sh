#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p results
exec > >(tee results/verification.log) 2>&1
rm -f results/axiom_audit.json results/axioms.log results/build_status.json results/regression.log
phase=static_checks
kernel=false
audit=false
trap 'rc=$?; printf "{\"exit_code\":%s,\"phase\":\"%s\",\"kernel_build_pass\":%s,\"axiom_audit_pass\":%s,\"full_manuscript_verified\":false}\n" "$rc" "$phase" "$kernel" "$audit" > results/build_status.json' EXIT
python3 scripts/coverage.py
python3 scripts/audit.py
phase=mathematical_regressions
if [[ "${RUN_REGRESSIONS:-1}" == 1 ]]; then
  for test in scripts/test_*_math.py; do
    python3 "$test" | tee -a results/regression.log
  done
else
  echo "Historical mathematical regressions skipped by RUN_REGRESSIONS=0." | tee results/regression.log
fi
phase=toolchain
command -v lake >/dev/null || { echo 'Lake missing: run bootstrap.sh for first setup.'; exit 2; }
phase=dependency_resolution
if [[ ! -f lake-manifest.json ]]; then lake update; fi
if [[ "${FETCH_CACHE:-0}" == 1 ]]; then lake exe cache get; fi
phase=kernel_build
lake env lean --version
lake build
kernel=true
phase=axiom_audit
lake env lean Audit/Axioms.lean | tee results/axioms.log
python3 scripts/audit.py results/axioms.log
audit=true
phase=implemented_declarations_verified
printf '%s\n' 'BUILD AND AXIOM AUDIT PASS: implemented declarations and root statement checks only. Full manuscript coverage remains open.'
