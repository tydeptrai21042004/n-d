Hartley ConversionComplete empty-case repair
Base: previous ConversionComplete patch, matching error at line 136 in commit 09aeee6.
Only the empty induction branch is changed. The simp tactic leaves Summable (fun x => (0 : ℂ)); exact summable_zero discharges it.
No theorem statements, imports, or proof obligations were removed.
Lean compilation is not executed in this environment.
Apply via git apply ConversionComplete_empty_case.patch, or overwrite Hartley/Extensions/ConversionComplete.lean from this archive.
In existing Colab checkout, run:
  export PATH="$HOME/.elan/bin:$PATH"
  lake build Hartley.Extensions.ConversionComplete
  RUN_REGRESSIONS=0 FETCH_CACHE=0 bash scripts/verify.sh
Only run full verification after the targeted build succeeds.
