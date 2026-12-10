Hartley repair for e910bf60a4c8e1358be9c5c5cc90a454149164eb
Apply all ZIP contents at repository root, preserving paths.
Only 4 Lean source files changed. All theorem statements preserved.
The guarded edits for these four files now target the e910bf6 source revision;
other historical repair entries are retained. Do not reapply older bundles.
The checksum script retains its existing filename for compatibility.
Run in existing Colab:
  git pull --ff-only origin main
  python3 scripts/check_repair_5e7a969.py
  export PATH="$HOME/.elan/bin:$PATH"
  RUN_REGRESSIONS=0 FETCH_CACHE=0 bash scripts/verify.sh
Do not delete .lake. Checksum preflight must pass for all 11 files.
Validation: baseline source count 25170; new count 25181.
Static integration 172/172; audit 1368 declarations; coverage 34 items.
V46/47 3075, V66 2532, V70 6032, V75 6396 numerical checks passed.
Patch applied to baseline and guarded edits tested twice; stale checksum rejected.
Lean and Lake were unavailable locally: new proof compilation not certified.
