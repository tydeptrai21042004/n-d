Hartley SeparableUpper repair — target commit bc94b07

Reported error: Hartley/Extensions/SeparableUpper.lean:17:54: No goals to be solved.
The previous parenthesized tactic sequence ran ring even after simp closed a branch.
The corrected proof uses <;> ring, which only runs on remaining goals.
No theorem statement, dependency, or other Lean source is changed.

For GitHub: extract at the repository root and replace the matching files.
edits.json is updated to prevent apply_and_verify.py from reintroducing the bad line.
repair.patch is the equivalent one-line diff for the failing source; do not apply it
on top of the replacement file. The existing helper is idempotent on this snapshot.

In the existing Colab checkout after pushing the changes:
  git pull --ff-only origin main
  bash scripts/check_module.sh Hartley.Extensions.SeparableUpper
  RUN_REGRESSIONS=0 FETCH_CACHE=0 bash scripts/verify.sh

Keep the current runtime and .lake directory to reuse the downloaded dependencies.
Static validation only: actual Lean/Lake compilation is unavailable in the repair
environment. The 45 blocked downstream modules must still be built; no kernel or
axiom-audit success is claimed.
