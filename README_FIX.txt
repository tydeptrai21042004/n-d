Hartley Lean 4.24.0 — repair for b4049ec (reported build)

Replace the four files at their matching repository-relative paths. These files were derived from the immediately preceding Hartley_BracewellHilbert_repair.zip, whose BracewellHilbert line numbers match the latest log. repair.patch provides an alternative minimal diff; do not apply both. manifest.json contains old/new SHA-256 hashes.

Fix: replace five occurrences of the failing YoungAdmissible 2 1 2 proof with norm_num followed by explicit add_comm. Remove the unreachable reflection fallback, unused simp argument and unnecessary tactic sequencing. Rename the unused hG binder to _hG; its type and all assumptions remain identical; repository calls are positional.

Run in the existing Colab checkout after copying or pulling replacements:
  bash scripts/check_module.sh Hartley.Extensions.BracewellHilbert
  RUN_REGRESSIONS=0 FETCH_CACHE=0 bash scripts/verify.sh
For a failed full build, run the existing Colab resume verifier to collect diagnostics.

Static validation: 172/172 local modules reachable, 1368 theorem candidates, 34 manuscript items (31 results and 3 definitions), 9972/9972 V73 numerical regression checks. Theorem headers unchanged except the unused binder spelling; no new sorry/admit/axiom, imports unchanged.
Limitations: Lean and Lake are not installed in this sandbox, and GitHub DNS lookup fails. The patch has NOT been kernel compiled here. The latest reported 48 downstream blocked modules may expose more errors. Do not treat this archive as full formalization or a passed axiom audit.
