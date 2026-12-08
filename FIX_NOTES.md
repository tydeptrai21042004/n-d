# Candidate build repair

Copy the Hartley directory into the repository root, preserving the paths.

- SeparableEndpoint: close constant arithmetic branches; simplify duplicate one-power rewrites.
- ConversionComplete: explicit kernel congruence, typed Bool vectors, sign pairing, finite sum interchange, star/tsum rewrite, dependent Hilbert equality, real trigonometric witness and explicit argument order.
- PDEHilbertComplete: repair the same conjugation rewrite preemptively.

The theorem headers are unchanged. No new sorry/admit/axiom was added. Root integration passes 172/172 in the supplied checkout. Lean compilation was not run in the preparation environment (Lean and Mathlib unavailable); this is a candidate patch, not a verified build.

Run from repository root:

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build +Hartley.Extensions.SeparableEndpoint +Hartley.Extensions.ConversionComplete
RUN_REGRESSIONS=0 FETCH_CACHE=0 bash scripts/verify.sh
```
