Hartley SeparableUpper repair — target commit 7c900b7

The current log reports one proof error at SeparableUpper.lean:169 and three linter warnings. The latest available source snapshot is from an earlier commit, but its unchanged failing proof and warning lines match the current log. The guarded edits refuse unexpected source versions. No other Lean module is overwritten.

Use the existing Colab checkout /content/n-d. Extract this archive and run:
  python apply_and_verify.py --repo /content/n-d

For source changes only:
  python apply_and_verify.py --repo /content/n-d --apply-only

The script does not pull GitHub, reinstall dependencies or clear .lake. It skips historical numerical regressions unless --full-regression is specified, runs the original full verifier and audits actual kernel output, and collects independent build errors. The diagnostic ZIP includes the exact source snapshot for further diagnosis. A failed build remains a failure.

Alternatively upload Hartley/Extensions/SeparableUpper.lean to your repository after confirming the file has no other local changes.

Static validation: patch application and repeated application, integration inventory, audit inventory and ZIP integrity. Lean is not available in this environment; actual proof compilation remains unverified.
