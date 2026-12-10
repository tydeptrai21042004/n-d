Hartley repair for commit e688f637a02986d2d8d946ff0d4d46d97cb0b1de

Upload the two Hartley/Extensions/*.lean files and edits.json preserving paths.
repair.patch is an alternative to copying the two Lean files, not an additional
patch to apply afterwards. README.txt is informational.

Fixes: LaplacianReflection line 16 matches subtraction rather than an
addition of a negative; PDEHilbertComplete lines 151 and 154 restrict simp to
real-to-complex imaginary-part reduction, with explicit sine zero/nonzero cases.
All mathematical theorem statements, imports, and linter settings are unchanged.

Validation: original archive plus six previous repair ZIPs reconstructed;
25045 source lines before repair match supplied build log. Guarded application
changed exactly two files; second application changed none. Root integration
172/172, static coverage 34 items (31 results and 3 definitions), 1368 audit
candidates, V46/47 3075/3075 and V75 6396/6396 numerical diagnostics passed.
No new proof placeholders. Lean and Lake unavailable in editing environment:
new proof elaboration and kernel compilation remain unverified. The supplied
log confirms 135/172 compiled, two failed, 35 blocked, zero warnings.

Resume in the existing Colab checkout:
  cd /content/n-d
  git pull --ff-only origin main
  export PATH="$HOME/.elan/bin:$PATH"
  lake build +Hartley.Extensions.LaplacianReflection +Hartley.Extensions.PDEHilbertComplete && RUN_REGRESSIONS=0 FETCH_CACHE=0 bash scripts/verify.sh
