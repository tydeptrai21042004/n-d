Hartley targeted repair and incremental verification
Target log: 1a1421c7807ce92bcc1e1570828a031ef3cb1b4c (Lean 4.24.0).
Current failure: FourierBanach, physicalL1Sequence_mem_candidate. Replace
incorrect memℓp_gen.mp and exact? with pinned Mathlib's lp.memℓp and
Memℓp.summable. Fix the reported BracewellHilbert tactic warning. Two
preventive HeatKernelSeries edits replace broad proof-search fallbacks
with explicit, verified API names (not locally kernel-tested).

In the existing Colab session, upload this ZIP and extract it OUTSIDE
/content/n-d. Run:
  python /content/hartley_fix/apply_and_verify.py --repo /content/n-d

The script only applies exact guarded edits, no git reset, no downloads,
no cache deletion. It defaults to RUN_REGRESSIONS=0 and FETCH_CACHE=0.
It invokes the existing full verifier and, if the kernel build fails,
checks independent leaf targets. The result ZIP contains real logs and
module status. A nonzero exit code remains a failure. Blocked modules
are not marked as passing. Use --apply-only to only edit source; use
--full-regression to include the historical numerical checks.
Commit the three changed Lean files to GitHub after checking the build.
Alternatively the three replacement Lean files and repair.patch are
included for manual integration. Do not overwrite unrelated newer edits.

Validation: applied twice to reconstructed prior snapshot (3 edits then
0 changes); integration 172/172; coverage 34 items / 31 results; generated
axiom inventory 1368; no explicit sorry/admit/axiom. Diagnostic report
checked against provided log. Actual Lean compilation unavailable locally
(no installed Lean and GitHub DNS failed); the new patch is a candidate.
No theorem statements, imports or verification success criteria changed.
Full manuscript coverage remains open even if kernel and audit pass.
