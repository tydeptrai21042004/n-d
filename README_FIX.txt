Hartley source repair for commit 4ef6f7247965a0a33c7a3bed6322da56e4d01155

Apply the seven Hartley/Extensions/*.lean replacements to the repository root.
Only those Lean files should be uploaded to GitHub; the patch and this README are review materials.
No changes to mathematical statements, imports, toolchain, dependency pins, root integration, or audit policy.

Reported BracewellFinite failures addressed: explicit summability for reflected terms, dimension annotation for encode, cancellation of the nonzero defect coefficient, and if_true normalization for delta.
Reported warning locations addressed in FourierBasicComplete, SeparableEndpoint, ConversionComplete, BracewellFinite.
Preventive fixes: reuse the already compiled finite-sum exchange theorem in LaplacianHilbert and LaplacianEnergyV69, and normalize delta conditions in CollisionV62.

From an existing Colab checkout (after uploading these files and fetching the updated Git commit):
  export PATH="$HOME/.elan/bin:$PATH"
  lake build +Hartley.Extensions.BracewellFinite
  RUN_REGRESSIONS=0 FETCH_CACHE=0 bash scripts/verify.sh

Static checks run: integration 172/172; coverage 34 labels (31 proof candidates, 3 definition candidates); audit inventory 1368 candidates; no explicit proof placeholders; changed declaration headers and imports unchanged.
Four numerical diagnostic scripts passed: V50 (1458), V63 (2118), V70 (6032), V75 (6396). These do not verify Lean proofs.

Limitations: Lean/Lake/Mathlib are not installed in the repair environment, and GitHub DNS resolution failed. No kernel build or axiom audit was performed here. The patch addresses all currently reported proof locations and warnings and specific downstream risks; it cannot guarantee the other blocked modules will compile. Full manuscript verification remains open even if the implemented-declaration build passes.
