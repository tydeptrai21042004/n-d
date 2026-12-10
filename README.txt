Hartley repair — commit 17a5a8bcc22405a4812a87376a5c4afcd185fe7f

This package contains a guarded source-editing script, not older complete source
files. The reported checkout has changes not present in earlier uploaded ZIPs.
It patches only six modules, preserving all other source content and theorem headers.
It checks every anchor before writing any file. A missing or ambiguous anchor
causes a nonzero exit, without applying partial repairs.

Run against the current checkout (do not reclone or reset):
  python3 repair_17a5a8b.py --repo /content/n-d --export /content/Hartley_17a5a8b_changed_lean.zip
  python3 repair_17a5a8b.py --repo /content/n-d --check-only

Then in /content/n-d, with the existing Lean toolchain and cache:
  export PATH="$HOME/.elan/bin:$PATH"
  lake build +Hartley.Extensions.CharacterAtomsV63 +Hartley.Extensions.StrictMultiplierV73 +Hartley.Extensions.LaplacianEnergyV69 +Hartley.Extensions.CollisionCompleteV71 +Hartley.Extensions.CollisionNormV70 +Hartley.Extensions.WaveBesselV67
  RUN_REGRESSIONS=0 FETCH_CACHE=0 bash scripts/verify.sh

Upload the generated changed-Lean ZIP contents to GitHub before running the auto
resume script again; that script resets the checkout to the remote revision.
No older edits.json or checksum script is replaced by this package.

Validation: five locally reconstructed modules checked for exact header equality,
idempotence, integration (172/172), static coverage (34/34), candidate audit
(1368), V63 2118, V70 6032, V73 9972, V75 6396. The two WaveBessel warning anchors
were checked against the pinned GitHub source and tested as snippets. CLI tested
on a fixture including those snippets. Lean/Lake unavailable locally: no kernel
compilation claim is made. Remaining blocked modules may expose new diagnostics.
