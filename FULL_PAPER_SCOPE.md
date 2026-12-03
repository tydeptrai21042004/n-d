# V41 — Full-paper formalization scope

The manuscript/source.tex is byte-identical to the manuscript uploaded on 3 December 2026. The aim is exact formalization of every mathematical claim, not only the principal theorems. The 34 labeled theorem/lemma/proposition/corollary/definition environments (31 results and 3 definitions) are tracked in coverage.csv. All entries are source-level statuses, not kernel certificates.

## V36 mathematical additions

- `Hartley.Extensions.EndpointCompletion`: four distinct point-mass output lower bound, exact candidate joint and mixed constants at (1,1,1), mixed (1,2,2) candidate using the original Young constant and full-domain upper estimate, and a combined five-clause endpoint candidate (including existing (1,∞,∞)).
- `Hartley.Extensions.LaplacianShift`: translated delta membership and convolution, physical Fourier translation rule, scalar character identity, coordinate phase, Fourier linearity and finite superposition, and the actual Targets.LaplacianSymbol candidate on l1.
- `Hartley.Extensions.LaplacianRange`: zero, continuity and corner value of the symbol. Its full pointwise range is already a candidate in SpectralReduction.lean. The essential range and operator spectrum are not certified by pointwise range alone.
- Coverage updates also identify already present scaling, Fourier inversion/injectivity, and large-r interpolation candidates. These are not newly developed proofs.

## Main open mathematical obligations

| Manuscript item | Required remaining work |
|---|---|
| thm:symbol | kernel-check weighted lp estimate; l2 extension from l1, energy identity, self-adjointness, essential range, spectrum, exact operator norm, exponential semigroup, sixth-order Taylor remainder |
| prop:young-interpolation | r<2 estimate without assuming the cited one-dimensional bound |
| prop:algebra | genuine Banach algebra/module norm packaging and completeness, sharp equivalence, closed even subalgebra, full character classification, Wiener sufficiency and explicit inverse norm |
| prop:spectrum-H | construct bounded normal operator on l2, exact multiplier relation, essential range, norm and resolvent |
| prop:sharp | all point mass collision cases, kernel-check separable sharp l1 candidate, joint l2 endpoint and mixed equality classification |
| thm:HY-conv | all sqrt(2) endpoint constants with actual approximating polynomials, finite-support nonattainment |
| prop:heat | Bessel generating series and integral bridge, strict positivity, summability, mass, actual Fourier transform, semigroup and operator agreement |
| thm:heat-eq | unconditional heat kernel hypotheses, Banach differentiability and uniqueness, positivity, mass, Hartley representation |
| thm:wave-eq | real even summable kernels, operator power series, derivatives and uniqueness, l^p and l2 estimates, Bessel J identity |
| thm:comp-finite-sharp | actual cyclic-grid orthogonality, finite inversion, interpolation, explicit witness and inverse norm by duality |
| all proof candidates | kernel build, no unproved additional assumptions, exact clause comparison against the printed theorem, physical normalization and endpoint hypotheses |

## Additional claims outside the 34 tracked environments

The previous coverage count excluded five remarks. They must not disappear from the final audit.

| Manuscript lines | Claim | Status |
|---|---|---|
| 316–318 | Fourier L2 convergence along arbitrary increasing finite exhaustion | Exact clause audit pending |
| 384–386 | Uniform bounded-frequency expansion and quartic anisotropy | Taylor remainder and uniformity open |
| 411–413 | Compact-open subgroup and Euclidean sharp-constant comparison | External result / exact formal statement not audited |
| 1041–1047 | No continuous L1 identity, including even subspace | Continuous Fourier/Hartley factorization and Riemann–Lebesgue argument open |
| 1188–1194 | Separable sharp constant strictly improves the transport bound | Sharp separable endpoint candidate added in V39; scalar comparison and kernel build pending |

Also audit unnumbered mathematical formulas and definitions, including the weighted measures, point-mass norms, reflection isometries, probability normalization, the Gamma/Beta moment formula, the finite-grid orthogonality preceding thm:comp-finite-sharp, error-bound corollaries and the four-point real predictor example preceding prop:comp-closed-loop. Definitions and exact theorem correspondence must be checked independently from numerical experiments. The empirical Hurricane ISABEL comparison is a reproducibility task, not a Lean theorem; verifying the actual floating-point implementation would be a distinct program-verification task.

## Acceptance criterion

1. `lake build Hartley` on the pinned Lean/Mathlib 4.24.0 toolchain succeeds, with every local module imported.
2. Named declaration axiom audit passes, with only standard Lean axioms allowed.
3. Every manuscript claim is matched to a kernel-checked declaration with equivalent hypotheses and conclusion; no additional mathematical assumptions are left unproved.
4. Open clauses and remarks above are closed. Numerical diagnostics are supplementary evidence only.

Current status: 31 mathematical results, 20 proof-candidate entries, 6 partial-candidate entries, 5 open/partial/design entries; 3 definition-candidate entries. No fresh successful kernel build. Full manuscript certification remains false.

## V38 additions across the remaining roadmap

- `SeparableEndpoint`: spacing invariance, actual tensor output identity and lower bound `2^d` for the original separable Young constant. The matching upper bound remains open.
- `EndpointRatios`: exact scalar error identities for concentrating endpoint ratios, without claiming the polynomial realization or nonattainment.
- `TransportedNorm`: actual submultiplicativity and module estimate, normalized complete carrier correspondence, inverse transform formula conditional on an existing inverse. Wiener sufficiency and a normed-algebra instance are still open.
- `BesselPositive`: positive-argument convergence of the defining I-series and positivity/evenness of the Bessel-product expression, not yet its identification with the integral kernel.
- `PDEScalar`: uniform pointwise Laplacian bound, heat multiplier derivative and wave initial values and derivatives. This does not prove the PDE in Banach spaces.
- `FiniteGridExtras`: actual finite matrix symmetry and the midpoint functional's sharp norm. Orthogonality/inversion and finite Hausdorff–Young interpolation remain open.

Current source-level statuses: 20 proof-candidate entries, 7 partial-candidate entries, 4 open/specification/design entries (31 results), 3 definition candidates. The prior V36 count above is historical. All 115 local modules are integrated; 954 named theorem/lemma candidates are audited by name. V38 exact arithmetic diagnostics: 5133 passed; historical tests not rerun. The toolchain phase still fails due to missing Lake. No declaration was newly kernel-certified.

## V39 additions

- `SeparableUpper`: prove the coordinate transport four-term identity by actual Fourier convolution covariance and bilinearity; induct on the coordinate list; obtain both finite-support and full-domain sharp separable l1 constant candidates, equal to 2^d, and bundle six sharp constants. The remaining collision cases and square-root-of-two sharpness/equality arguments are open.
- `LaplacianBound`: translation isometry for all positive exponents, finite norm sum, weighted difference bound and membership on all manuscript lp spaces. This is not a spectral theorem or a Banach operator construction.
- `PDEEvolution`: scalar wave first-order system and sine second derivative. The existing conditional heat semigroup reduction is retained rather than duplicated. No new Bessel-integral bridge was proved.
- New diagnostics: 200 exact coordinate identities, 4 exact sharp tensor witnesses, 80 sampled separable norm estimates and 500 sampled Laplacian norm estimates. None is a kernel proof.

V39 retains the same source coverage categories: 20 proof-candidate, 7 partial-candidate, 4 open/specification/design entries and 3 definition candidates. 118 modules, 981 named theorem/lemma candidates. The unchanged manuscript is the exact source of the targets. Kernel status remains blocked, not passed.

## V40 additions

- `CyclicGram`: arbitrary integer frequency reduction modulo m, cyclic character sums including aliasing, joint Hartley Gram cancellation and separable product Gram, generic normalized inverse and square-moment Parseval. The actual `Targets.FiniteInversion` has a proof candidate. General finite Hausdorff–Young sharpness and inverse norm duality remain open.
- `EndpointProfiles`: finite character polynomial realization on the original Fourier and Hartley transforms; actual nonzero finite witnesses for `(1+cos(y_j-pi/4))^N`. Integrated moment ratios, five sharp constant equalities and nonattainment still require completion.
- No new axioms or manuscript changes. Both modules are uncompiled. The historical regression suite was not rerun; V40 diagnostic counts are in results/v40_math.log. The 34 tracked manuscript items are not a certification of exact clause correspondence.

## V41 additions

- `FiniteSharpUpper`: connect the actual cyclic Gram candidate to finite matrix interpolation; remove the normalized-input restriction; derive the joint and separable forward upper estimates for all real conjugate exponents 1<p<=2 in normalized moments. Add the p=1 pointwise upper bound and explicit sharp p=1 witnesses for all positive multiples of eight. General finiteC equalities, interior attaining witnesses in Lean and inverse norm duality are still open.
- `SpectralMultiplier`: physical measure support, compact-box positive gap for an actual nonvanishing shifted Hartley symbol, L2 multiplier bound and reciprocal-symbol L2 membership and two-sided a.e. inverse. The actual lattice operator conjugacy, spectral equality, exact norm and normality remain open.
- 2444 supplementary floating-point checks (1176 forward, 1176 inverse, 56 manuscript witness ratios, 36 reciprocal multiplier checks). Inverse and interior witness diagnostics do not imply Lean proofs. Historical tests not rerun.
- Source-level status: 20 proof-candidate entries, 9 partial-candidate entries, 2 open partial specifications, 3 definitions. No new Lean kernel certification.

## V42 additions

- `FiniteNormBridge`: normalized finite counting measure and real-moment formulas, forward/inverse equality for each input ratio and hence the actual optimal constants including p=1. New `Targets.finiteInverseC` tracks the previously omitted inverse clause. Exact original `Targets.finiteC` endpoint candidates at p=1 (positive multiples of eight, positive dimension) and p=2 (all positive grids). Interior sharp lower witnesses and the arbitrary interior exponent bridge still require completion.
- `HeatFrequencyNorm`: actual physical-frequency L2 two-sided heat bound, L2 preservation, semigroup multiplication identity. No assertion of operator-level lattice differentiability, Bessel integral bridge, or spectrum equality.
- Only static integration and fresh numerical diagnostics were run locally; the Lean toolchain is absent and GitHub DNS resolution failed. No new kernel certification. Historical diagnostics not rerun. Source-level categories unchanged.

## V43 additions

- `FiniteInteriorSharp`: actual two-point joint witness and tensor-product separable witness, flat output magnitude from modular trigonometry, and general moment identity derived from Parseval. Both interior real-moment sharp ratio candidates are developed. A generic attained-bound bridge to `Targets.finiteC` is added. Grid-specific assembly of the interior and endpoint clauses into `Targets.FiniteSharp` remains open; all proofs are uncompiled candidates.
- Fresh floating-point diagnostics only; no change to manuscript or existing coverage categories. Lake remains unavailable. No kernel certification claimed.

## V44 additions

- `FiniteSharpComplete`: interior finiteC assembly on the original cyclic grids, all-exponent forward sharpness candidate `finiteSharp_v44_candidate : Targets.FiniteSharp`, and expanded four-constant target `Targets.FiniteSharpAll` with candidate `finiteSharpAll_v44_candidate`. Uses V41 upper estimates, V42 endpoints and inverse normalization, and V43 actual witnesses. No mathematical hypotheses added to the original theorem.
- Source-level coverage changes one partial candidate to a full-statement proof candidate. The designation is provisional; compilation and exact semantic review remain pending.
- Fresh V44 floating-point diagnostics verify the actual forward and inverse matrix witness ratios, not Lean elaboration or kernel correctness. No manuscript changes.
