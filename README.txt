Hartley repair for commit 1518d02 (V75 source)

Upload the four Lean files and edits.json at their original paths. repair.patch is an alternative to copying these files; it targets the reconstructed prior source snapshot with the ccd871b repair already applied. README.txt is informational. Do not apply both methods.

Scope: proposed proof repairs for all distinct source diagnostics in the 1518d02 log. HeatStrictPositive also repaired proactively for the missing complex sum API, cast precedence, and mapped-series endpoint. Prior fixes retained. Original theorem statements and definitions unchanged. Local heartbeat limit of 1000000 only for heatKernel_nonnegative_v45_candidate, which timed out in the log. No linter disabled and no new axioms or placeholders introduced.

Validation: static integration 172/172, 1368 theorem candidates, 31 mathematical result candidates and 3 definition candidates. Guarded repair applied and rerun successfully; patch applicability checked against reconstructed baseline. V45 (498), V46/47 (3075), V75 (6396) numerical regressions passed. No Lean or Lake installed in editing environment; compilation and warning-free status remain unverified. 129 local modules confirmed in original log, 1 failed, 42 blocked. Source snapshot reconstructed from supplied V75 ZIP and previous repair ZIP, not fetched from GitHub.

After uploading, in existing Colab checkout:
  cd /content/n-d
  git pull --ff-only origin main
  bash scripts/check_module.sh Hartley.Extensions.HeatKernelSeries
  RUN_REGRESSIONS=0 FETCH_CACHE=0 bash scripts/verify.sh

Do not clear .lake. Retain the verifier output ZIP if additional errors occur. Successful source build is not full manuscript statement-equivalence certification.
