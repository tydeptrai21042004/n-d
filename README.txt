Hartley repair for commit bbac011f003ec6e818a0df36117134021182f66f

Upload the two Hartley/Extensions/*.lean files and edits.json to the existing
repository preserving paths. repair.patch is an alternative to copying the
Lean files; README.txt documents the repair. Do not apply the patch twice.

Changes:
- LaplacianHilbert: remove unreachable ring after field_simp; delimit the
  entire three-point summand of latticeGenerator; explicitly type the finite
  family and its l1 membership; separate scalar distribution from simplification
  in both finite-product-sum calculations; beta-reduce the Fourier symbol
  before rewriting omega_even.
- LaplacianSpectralV57: proactively repair the same omega_even rewrite.
All public theorem signatures in both edited modules are unchanged. The generator
body is corrected to express the intended three-point stencil per coordinate.
No explicit proof placeholders added and no linter disabled.

Validation: reconstructed previous source contains 25049 Lean lines as in
supplied log. 172/172 integrated modules, 34 tracked items, 31 result candidates,
1368 theorem candidates. V50 1458/1458, V46/47 3075/3075, V75 6396/6396
numerical checks passed. Guarded patch application (2 files then 0), forward
and reverse patch applicability passed. Lean/Lake unavailable locally;
these are proposed source repairs, not kernel-certified proofs. Latest user
log confirms 137/172 modules compiled, one failed, 34 blocked. The reported
'sorry' warning occurs during elaboration of invalid source; no explicit
sorry is present in the repaired source (static coverage check).

Resume with existing cache:
  cd /content/n-d
  git pull --ff-only origin main
  export PATH="$HOME/.elan/bin:$PATH"
  lake build +Hartley.Extensions.LaplacianHilbert && RUN_REGRESSIONS=0 FETCH_CACHE=0 bash scripts/verify.sh
