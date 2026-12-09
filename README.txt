Hartley minimal follow-up repair for commit e0a5b0e

Copy Hartley/Extensions/HeatKernelSeries.lean and edits.json to the repository
at their original paths. repair.patch is an alternative to copying the Lean
file; it targets the previous repair snapshot. Do not apply it a second time.
README.txt is informational.

Fixes: supply explicit positivity proof hh to heatJump_symbol_v45_candidate;
replace unnecessary sequence focus with ordinary sequential tactics.
No statement or definition changes; no placeholder or linter suppression.

Validation: 172/172 root integration; 34 tracked items, 31 result candidates,
3 definitions; audit generated for 1368 theorem candidates; V75 numerical
regressions 6396/6396; guarded edit idempotency and patch applicability pass.
Source reconstructed from original V75 ZIP and three earlier repair ZIPs.
Lean/Lake not installed here, so kernel build and warning-free status are
not yet independently confirmed.

Resume in the existing Colab checkout:
  cd /content/n-d
  git pull --ff-only origin main
  export PATH="$HOME/.elan/bin:$PATH"
  lake build +Hartley.Extensions.HeatKernelSeries
  RUN_REGRESSIONS=0 FETCH_CACHE=0 bash scripts/verify.sh

Preserve .lake and the existing Mathlib cache. 42 downstream modules remain
blocked in the supplied log. Do not interpret static coverage as kernel proof.
