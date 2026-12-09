Hartley follow-up repair for commit af6cf606e539b1e18f40decacab84040236efc33

Upload the three Lean source files and edits.json to the existing repository,
preserving their paths. repair.patch is an alternative to copying the three
Lean files, not an additional patch to apply after copying. README.txt is
informational. The cumulative edits.json also preserves earlier repairs.

Repairs:
- HeatStrictPositive: explicit singleton-sum inequality over the local function
  a; pointwise integer-ring normalization of both reachability induction
  steps; remove unused simplifier arguments.
- WaveSeries: specify the lattice dimension in the norm equality and both
  Fourier symbol clauses; preserve the positive-spacing argument (rename it
  _hh, as it is not needed in this proof); use sequential field normalization;
  cancel the nonzero wave denominator with eq_div_iff rather than field_simp.
- FourierAlgebraComplete: replace two unnecessary sequence-focus operators
  with sequential tactics.

Validation in the editing environment:
- Original V75 repository reconstructed using four previous repair ZIPs.
- Source patch applicability and reverse applicability checked.
- Guarded edits applied to previous snapshot, then reapplied with zero changes.
- Root integration 172/172; coverage 34 items, 31 result candidates, 3 definitions.
- Audit generation: 1368 theorem candidates; static proof-placeholder scan passed.
- V45 tests 498/498; V46/47 tests 3075/3075; V75 tests 6396/6396.
- Lean/Lake are unavailable here; the repaired proofs have not been compiled.
  These checks do not establish kernel correctness or a warning-free build.

Resume in the existing Colab checkout after uploading to GitHub:
  cd /content/n-d
  git pull --ff-only origin main
  export PATH="$HOME/.elan/bin:$PATH"
  lake build +Hartley.Extensions.HeatStrictPositive +Hartley.Extensions.WaveSeries +Hartley.Extensions.FourierAlgebraComplete
  RUN_REGRESSIONS=0 FETCH_CACHE=0 bash scripts/verify.sh

Retain .lake and the Mathlib cache. The supplied log establishes 133 compiled
local modules, two failed modules and 37 blocked modules. The blocked modules
are not yet certified and may reveal further errors.
