Hartley repair for d5b2b312331ddd8622c737f34466c0f75fd6feb1

Extract into the repository root; overwrite Hartley/Extensions/ConversionComplete.lean.
No other source file is changed. The pinned toolchain and all theorem statements are unchanged.

Existing Colab runtime (do not delete .lake):
  cd /content/n-d
  export PATH="$HOME/.elan/bin:$PATH"
  bash scripts/check_module.sh Hartley.Extensions.ConversionComplete
  RUN_REGRESSIONS=0 FETCH_CACHE=0 bash scripts/verify.sh

If starting a new runtime, the original bootstrap/dependency installation is required.
The repair passed static integration (172/172), coverage (34 items), and unchanged audit inventory (1368 declarations).
Lean compiler and Mathlib are not installed in the patch-generation environment. Actual kernel compilation and axiom validation are not confirmed.
50 previously blocked modules must still compile. Do not interpret this patch as complete manuscript verification.
