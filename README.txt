Hartley repair for 4c7f6f4 (Lean 4.24.0)

Upload the files at their existing paths. This patch targets the reconstructed 4c7f6f4 source, not an older checkout. The guarded edits for the three changed modules start from that revision; other entries retain earlier repairs.

Changes: EvolutionUniquenessV61, SpectralLocalization, SpectralConjugacy. Local elaboration limits increased only for the spectrum theorem. No theorem conclusions weakened, no proof placeholders or linter suppression.

Run in existing checkout:
export PATH="$HOME/.elan/bin:$PATH"
RUN_REGRESSIONS=0 FETCH_CACHE=0 bash scripts/verify.sh

Static checks only; Lean kernel compilation must be confirmed on the pinned toolchain.
