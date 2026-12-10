Hartley repair for commit ce461b8a47084fd3e55c6020832b42d2c9a797f1
Upload the six Lean source files and the updated edits.json to the repository,
preserving relative paths. repair.patch is an alternative for the latest
reconstructed pre-repair source; do not apply it after copying the files.
The cumulative edits.json accepts the recorded baseline or final source for
the changed files; for intermediate versions, use the full files or patch.
Fixes all eight reported source error locations and nine distinct warning
locations; also proactively replaces two unavailable derivative API calls in
WaveOrbitV65. Local heartbeat limits raised only for laplacian_spectral_core.
No theorem hypotheses or conclusions weakened; one unused existential binder
renamed. No new sorry/admit/axioms, no linter disabled.

Static checks passed: integration 172/172, coverage 34 items (31 results),
audit generation 1368 candidates, theorem header comparison, patch application,
guard idempotency, V53–55 1044, V56–60 1226, V75 6396 numerical checks.
Lean and Lake unavailable locally: no kernel compilation or axiom certification.

In existing Colab runtime:
  cd /content/n-d
  git pull --ff-only origin main
  export PATH="$HOME/.elan/bin:$PATH"
  RUN_REGRESSIONS=0 FETCH_CACHE=0 bash scripts/verify.sh
Keep .lake and existing dependencies. The current log confirms 143/172 local
modules; three fail and 26 remain blocked.
