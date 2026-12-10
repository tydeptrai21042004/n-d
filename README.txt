Hartley repair for commit 4f252c6dfda52677bdf1aca910e239ca42d6acad

Upload all files preserving paths. Do not overwrite with older bundles.
Run python3 scripts/check_repair_5e7a969.py before building.
Targeted build:
  lake build +Hartley.Extensions.CollisionV62 +Hartley.Extensions.WaveBesselV67 +Hartley.Extensions.HeatCompleteV66 +Hartley.Extensions.NonattainmentV58 +Hartley.Extensions.BesselPhysicalV66
Then RUN_REGRESSIONS=0 FETCH_CACHE=0 bash scripts/verify.sh
Keep the .lake cache. Source reconstructed from prior artifacts and cumulative guarded edits; original count 25200 matches log. Candidate repairs only; no Lean compiler available in editing environment. No theorem conclusions weakened. The unused continuity hypothesis is retained with an underscore. The previous four reported modules plus the Bessel warning are addressed; downstream failures may remain. The patch is relative to the reconstructed 4f252c6 source.
