#!/usr/bin/env bash
# Compile a selected module and dependencies, preserving its actual build log.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
module=${1:-Hartley.FrequencyMeasure}
[[ "$module" =~ ^Hartley(\.[A-Za-z0-9_]+)*$ ]] || { echo 'Invalid module name'; exit 2; }
mkdir -p results
command -v lake >/dev/null || { echo 'Lake is unavailable'; exit 2; }
[[ -f lake-manifest.json ]] || lake update
lake build "+${module}" 2>&1 | tee "results/${module}.build.log"
printf 'Selected module and dependencies compiled: %s\n' "$module"
