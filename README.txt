Hartley follow-up repair for commit 180fd88dcf72806b3266f92ede09801f72823c93

Upload Hartley/Extensions/WaveSeries.lean and edits.json, preserving paths.
repair.patch is an alternative to copying WaveSeries.lean, not an extra
patch to apply afterwards. README.txt is informational.

Reported diagnostics:
- WaveSeries.lean:30:87: norm invariance under negation remains unsolved.
- WaveSeries.lean:34:12: seqNorm_scalar is an unused simp argument.
- WaveSeries.lean:142:18: unnecessary sequence focus.

Repair: rewrite with seqNorm_scalar before running simp, so simplification
cannot remove the scalar-multiplication expression before that theorem is
applied. Replace the reported unnecessary <;> with sequential tactics.
No mathematical assumptions, theorem statements, modules or linter settings
are changed. Previous successful repairs remain in the cumulative edits.json.

Validation: reconstructed original repository plus all five preceding patches;
source line count before patch agrees with the supplied log (25044).
Guarded apply-only changed exactly one file; second invocation changed none.
Integration 172/172; static coverage 34 items, 31 results and 3 definitions;
1368 theorem candidates; no explicit proof placeholders; V46/47 3075/3075;
V75 6396/6396. Lean/Lake unavailable here: kernel compilation is NOT verified.
The latest log confirms 134 local modules, 1 failed, 37 blocked. The blocked
modules may expose additional errors once WaveSeries compiles.

Resume in existing Colab checkout (no cache deletion or reinstallation):
  cd /content/n-d
  git pull --ff-only origin main
  export PATH="$HOME/.elan/bin:$PATH"
  lake build +Hartley.Extensions.WaveSeries && RUN_REGRESSIONS=0 FETCH_CACHE=0 bash scripts/verify.sh
