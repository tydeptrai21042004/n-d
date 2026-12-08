Hartley proof repair for commit 36a994c64e2a5d9c164e20e45a37802a00e0fc1d
Target: Lean 4.24.0, Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7.

Extract the Hartley directory over the existing repository, or use the unified patch with git apply --check followed by git apply. Do not apply both.
This is a source repair candidate, not a certified successful build. It addresses the 14 reported error locations in BracewellHilbert and repeated downstream issues in four modules. All statements and assumptions are unchanged. The unused hG parameter is retained for API compatibility; it may still produce a harmless warning. No modules or audit checks are bypassed.

From an existing checkout with the cached toolchain:
  export PATH="$HOME/.elan/bin:$PATH"
  lake build +Hartley.Extensions.BracewellHilbert
  RUN_REGRESSIONS=0 FETCH_CACHE=0 bash scripts/verify.sh
Use RUN_REGRESSIONS=1 to repeat historical diagnostics if desired.

Local checks: integration 172/172, coverage inventory 34/34, audit inventory 1368, unchanged theorem declaration headers, no explicit placeholders, 54577 numerical/exact diagnostics passed across v29, v39, v40, v41, v75. No kernel build or axiom audit was executed: no Lean installation and container DNS failed for GitHub. The 48 blocked modules have not been compiled. A successful full root build and actual axiom audit are required before claiming verification of implemented declarations. Full manuscript coverage is a separate requirement.
