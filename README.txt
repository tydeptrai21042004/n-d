Hartley repair for bf92bee3a7b1c7f84d7ef1cf83ee2496d7c6ffbf
Upload all seven files preserving their paths, replacing existing copies.
Only 3 Lean modules changed; all theorem statements are retained.
BesselPhysicalV66: indicator/subtype sum with direct equality; normalization
with real inverse-power identity before casting; remove redundant sequencing.
SharpDualityV56: explicitly convert real exponent 2 to natural exponent 2
before applying the square-root identity.
WaveOrbitV65: remove five unnecessary sequence focuses and redundant push_cast.
The baseline is reconstructed from original and previous repair bundles,
including LaplacianSpectralV57 recovered from its previous full-source guard.
Baseline source count 25181 matches log; updated count 25200.
Guarded repairs target bf92bee sources for the three changed modules.
The checksum script retains its filename and checks 11 files.
In the existing Colab checkout, use:
  git pull --ff-only origin main
  python3 scripts/check_repair_5e7a969.py
  export PATH="$HOME/.elan/bin:$PATH"
  lake build +Hartley.Extensions.BesselPhysicalV66 +Hartley.Extensions.SharpDualityV56 +Hartley.Extensions.WaveOrbitV65
  RUN_REGRESSIONS=0 FETCH_CACHE=0 bash scripts/verify.sh
Do not delete .lake. No new proof placeholders or linter suppression.
Static integration 172/172; coverage 34 items; audit 1368 theorem candidates.
V66 2532/2532, V46/47 3075/3075, V75 6396/6396 numerical tests passed.
Guarded application tested on baseline and on patched source; patch dry-run
and real application passed; checksum rejects stale sources.
Lean/Lake unavailable locally; no new kernel compilation is claimed.
