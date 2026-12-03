# Hartley formalization — V75

**Provisional full-statement source-candidate inventory: 31/31; 0 partial; 0 open; 3 definitions.** The previous 29 classifications are inherited from V73. V74–V75 add combined proof attempts for the two remaining manuscript propositions. This is not a report of 31 verified proofs: the Lean compiler has not elaborated these declarations or their dependencies locally. The formal statements still require an exact semantic correspondence audit.

## New modules

- `SeparableCollisionV74`: arbitrary-coordinate tensor factorization on actual weighted l1, product of normalized atoms, exact separable collision count, spacing invariance for all three Young constants.
- `MixedEqualityV74`: null character level sets, strict scaled two-term triangle, a.e. Fourier strictness for at least two nonzero coefficients, strict mixed l2 estimate on c00.
- `SharpCompleteV74`: equality iff a nonzero finite first input is a scalar atom (nonzero finite second input), sufficient equality for all l2 second inputs, all collision/endpoint/spacing/nonattainment clauses, non-submultiplicativity; `sharpAllWithDefect_v74_candidate`.
- `AlgebraTransportV75`: separable l1 coefficient isometry and product transport, unit, character classification on the complete carrier and both Hartley coordinate systems, closed complete even carrier.
- `InverseExampleV75`: exact physical symbol, arccos zero at or beyond the threshold, atom transported norm, extremal evaluation, exact inverse norm via the existing Wiener candidate and inverse equation.
- `AlgebraCompleteV75`: full algebra proposition attempt `algebraAll_v75_candidate`, including Fourier laws, sharp norm equivalence, isometry, unique identities, mixed defects/module, even subspace and inverse example.

The necessary mixed equality result is formulated on c00, as in the printed sharp constant definition. Sufficiency covers every l2 second input. An arbitrary-l1/l2 necessity extension is not claimed. Algebra completeness is expressed using explicit isometric coordinate carriers, not global convolution multiplication instances.

Independent tests: `OPENBLAS_NUM_THREADS=1 python3 scripts/test_v75_math.py` (6396/6396 numerical checks passed). The current manuscript and original `Hartley/Targets.lean` are unchanged. Static integration and proof-placeholder scans pass. Actual kernel build and axiom audit remain blocked by missing Lake; pinned Mathlib API compatibility is unknown. Historical regressions were skipped. The sole remaining phase is real build, repair and exact statement/axiom audit; no acceptance or verification claim is made on the strength of source counts.

Historical documentation follows.

# Hartley formalization — V73

Current provisional source inventory: **29/31 full-statement proof candidates; 2 partial; 0 open; 3 definitions.** The earlier 28 classifications are inherited, not independently verified. V73 contains a combined source attempt for all printed HY-convolution clauses. No successful Lean compilation is claimed.

- `CollisionCompleteV71.lean`: distinct finite atom norm, equal/opposite and generic collision cases, zero-input branches, combined joint/mixed collision norm candidate.
- `WienerV72.lean`: local convolution-ring instances on the existing weighted Fourier L1 carrier; general nonunit-character theorem and full `Targets.Wiener` proof attempt; exact inverse norm using an extremal contractive character and the inverse equation.
- `StrictMultiplierV73.lean`: null affine phase levels, countable saturation sets, finite Hartley a.e. strictness, strict L2 comparison and multiplier estimate.
- `HYNonattainmentV73.lean`: three strict joint endpoint estimates, two strict mixed estimates by unitary Phi transport, weighted scaling, and `hyConvolutionAll_v73_candidate` assembling the printed HY proposition.

Independent regression: `OPENBLAS_NUM_THREADS=1 python3 scripts/test_v73_math.py` — **9972/9972 numerical checks passed**. These are finite support collision/endpoint computations, scaling and numerical inverse coefficient checks, not kernel proofs. Current public Mathlib API documentation was consulted; pinned v4.24.0 compatibility is unverified. Original manuscript and Targets.lean unchanged. Remaining partial results: `prop:sharp` (separable coordinate collision count and mixed equality characterization), `prop:algebra` (full transport and printed inverse example instantiation). Lake is unavailable locally; the kernel audit cannot run. Historical regression suites skipped.

Historical documentation follows.

# Hartley formalization — V70

Current provisional source inventory: **28/31 full-statement proof candidates; 3 partial; 0 open; 3 definitions.** The 27 earlier classifications are inherited, not independently certified. V70 is an uncompiled full-statement attempt at the Laplacian proposition, not a completed formal verification.

V69–V70 additions:

- `LaplacianTaylorV69.lean`: six derivative steps for the global cosine remainder, physical stencil remainder, and both multidimensional bounds.
- `LaplacianEnergyV69.lean`: absolute summability of cross products, infinite-lattice translation/reindexing, weighted complex energy, nonnegativity, and operator exponential semigroup law.
- `LaplacianCompleteV70.lean`: weighted physical-L2/coefficient bridge, intertwining of the negative spectral generator with the physical heat evolution, combined `laplacianAll_v70_candidate` including the Fourier multiplier, self-adjointness, spectrum, norm, energy, exponential and Taylor clauses.
- `CharacterBasisV70.lean`: lattice atoms as unit coordinate vectors, multiplicative character determined by basis, principal-argument frequency parametrization and extension to continuous Fourier-algebra functionals on all l1. Wiener sufficiency and full Hartley algebra assembly remain partial.
- `CollisionNormV70.lean`: exact weighted norm of a finite sum of distinct atoms, collision-location distinctness, and the opposite-point Hartley norm. Other norm cases and equality classifications remain partial.

Independent regression: `OPENBLAS_NUM_THREADS=1 python3 scripts/test_v70_math.py` — **6032/6032 numerical assertions passed** (NumPy, mpmath). This is high-precision scalar and finite periodic grid testing plus finite atom/character calculations, not a Lean proof. Historical suites were skipped. Original manuscript and Targets.lean unchanged. Three remaining partial results: `prop:sharp`, `thm:HY-conv`, `prop:algebra`. Lean/Lake unavailable locally; kernel build, API compatibility and axiom audit remain unverified. Run pinned CI or bootstrap/verify on a network-enabled machine.

Historical documentation follows.

# Hartley formalization — V68

Current provisional source inventory: **27/31 full-statement proof candidates; 4 partial; 0 open; 3 definitions.** The 26 previous classifications are inherited from V66, not independently certified. The new wave classification is a source-level attempt at all printed clauses, not a successful Lean proof or a completed statement-equivalence audit.

V67–V68 changes:

- `Hartley/Extensions/WaveBesselV67.lean`: signed even-order Bessel J coefficient extraction, alternating exponential identity, circle normalization, half-angle integral equality for pi-periodic functions, and the exact physical Bessel target `waveBesselIdentity_v67_candidate` (all real times).
- `Hartley/Extensions/WaveCompleteV67.lean`: `waveEquationAll_v67_candidate` combines real/even L1 kernels, all-exponent weighted C2 evolution, initial velocity, closed-halfline first-order uniqueness, mixed and Fourier convolution formulas, hyperbolic and L2 bounds, and the one-dimensional Bessel identity.
- `Hartley/Extensions/CharacterContractiveV68.lean`: convolution powers of the actual Fourier L1 algebra, norm and character evaluation identities, automatic contractivity for continuous unital multiplicative functionals and atom unit modulus without assuming contractivity.

Independent regression: `OPENBLAS_NUM_THREADS=1 python3 scripts/test_v68_math.py` — **1866/1866 numerical assertions passed**. It checks quadrature, Bessel series and finite-periodic character identities, not Lean proof terms. Historical numerical suites were skipped in this run. Remaining partial manuscript results: `prop:sharp`, `thm:HY-conv`, `prop:algebra`, `thm:symbol`. No change to the manuscript or original Targets.lean. Lean/Lake unavailable locally; run the pinned toolchain CI or the existing bootstrap/verify commands on a network-enabled machine. No kernel verification or successful API repair is claimed. Current public Mathlib documentation was consulted for the interval-integral and Archimedean APIs; compatibility with the pinned v4.24.0 release remains to be checked by compilation.

Historical documentation follows.

# Hartley formalization — V66

Current source inventory: **26/31 full-statement proof candidates; 5 partial; 0 open; 3 definitions.** This is a provisional source classification, not verified theorem coverage. The 24 earlier classifications are inherited from V63, not independently re-certified. No candidate has been kernel-certified in this environment.

V64–V66 changes:

- `EvolutionUniquenessV61.lean`: revised integrating-factor uniqueness using derivatives on the closed halfline.
- `AllExponentEvolutionV64.lean`: bounded convolution action from the normalized L1 carrier into the actual weighted Lp space (including infinity), intertwining with the lattice Laplacian, heat kernel/orbit identification and combined `heatEquationAll_v64_candidate`.
- `WaveOrbitV65.lean`: scalar Fourier evaluation of the first-order wave block, both kernel orbits, all-p representation, C2 and initial velocity/halfline uniqueness candidates. The Bessel J bridge and combined wave theorem remain partial.
- `BesselPhysicalV66.lean`: signed exponential diagonal extraction, Bessel I coefficient, inverse Fourier scaling and multidimensional product integral candidates.
- `HeatCompleteV66.lean`: L2 exponential identification and combined `heatKernelAll_v66_candidate` for the original heat kernel proposition.

New independent regression: `OPENBLAS_NUM_THREADS=1 python3 scripts/test_v66_math.py` (NumPy/SciPy), **2532/2532 numerical assertions passed**. These tests use finite periodic matrices for evolution and direct quadrature for Bessel coefficients. They do not test the Lean proof terms or establish infinite-lattice theorems. Historical regression suites were skipped in this run. The manuscript and original Targets.lean are unchanged. The five remaining partial results are `prop:sharp`, `thm:HY-conv`, `prop:algebra`, `thm:symbol`, `thm:wave-eq`. Lake is unavailable locally; compilation and axiom auditing remain blocked. See `coverage.csv` and `results/build_status.json`. Run the existing GitHub workflow or `bash scripts/bootstrap.sh` followed by `FETCH_CACHE=1 RUN_REGRESSIONS=0 bash scripts/verify.sh` on a network-enabled machine.

Historical documentation follows.

# Hartley formalization — V63

Current inventory: **24/31 full-statement source candidates; 7 partial; 0 open; 3 definitions**. No coverage promotion is claimed. All source candidates remain uncompiled. V61–V63 adds five modules:

- `EvolutionUniquenessV61.lean`: integrating factor derivative and inverse, bounded ODE uniqueness, wave block uniqueness and intertwining; weighted counting AE equality and concrete Lp Laplacian construction including infinity.
- `KernelEvolutionV62.lean`: actual L1 Fourier evaluation of the bounded-generator orbit; heat kernel and solution identification with that orbit; L1 derivative and uniqueness candidates.
- `CollisionV62.lean`: exact four-atom pointwise formulas for both products and equal/opposite collision reductions for arbitrary positive h. Norm-case assembly and full equality/nonattainment remain partial.
- `FourierCoefficientV63.lean`: termwise character coefficient integral with collisions, absolute double exponential coefficients, integer-order filtered coefficient and product of exponentials. Full Bessel identity on the physical box remains partial.
- `CharacterAtomsV63.lean`: multiplicative functional values on normalized atoms, assuming contractivity and unitality. Character classification and Wiener sufficiency remain partial.

New independent regression: `OPENBLAS_NUM_THREADS=1 python3 scripts/test_v63_math.py` (NumPy and SciPy), 2118/2118 checks passed. These finite numerical regressions are not Lean verification. Historical tests skipped. The source and theorem targets remain unchanged. See `coverage.csv` for clause-level gaps. Run `bash scripts/bootstrap.sh` then `FETCH_CACHE=1 RUN_REGRESSIONS=0 bash scripts/verify.sh` or the existing GitHub Actions workflow. Lake remains unavailable here; kernel/API verification is blocked. No theorem candidate is certified.

Historical documentation follows.

# V60 — Full-paper formalization scope

## V56–V60 (current source development)

- `SharpDualityV56.lean`: finite bilinear point-pairing and norming vector; candidates for both remaining infinity-output sharp constants and combined `Targets.SharpEndpoints`.
- `AlgebraClosureV56.lean`: actual Hartley product/module transport, unit uniqueness, maximal even subalgebra and inverse equivalence. Wiener sufficiency and character classification remain open.
- `LaplacianSpectralV57.lean`: even generator, nonnegative real symbol, exact spectrum and operator norm, self-adjointness candidates on the weighted L2 space.
- `NonattainmentV58.lean`: strict kernel bound, finite coefficient saturation and strict complex triangle candidates; measure-zero/integrated strictness and complete equality classification are outstanding.
- `BesselDiagonalV58.lean`: exact diagonal reindexing of the exponential product for the I and even J series, J absolute summability and order symmetry. Fourier-integral identification remains open.
- `EvolutionV59.lean`: concrete L1 convolution generator as a bounded operator; exponential orbit derivative and initial value; wave block generator, displacement and initial velocity. The all-exponent kernel identification, full uniqueness and differentiability claims remain open.
- V60: pinned Lean/Mathlib 4.24.0 CI workflow with build and axiom audit, and independent numerical regression suite. The local verification script exits 2 at toolchain setup (Lake absent; attempted network installation unavailable). No actual compilation or API repair certified.
- Current inventory: **24 full-statement source candidates, 7 partial candidates, 0 open specifications, 3 definitions**. The endpoint subtarget is not a substitute for the full printed sharpness and equality propositions. No coverage promotion is claimed. All source candidates are uncompiled.
- Fresh numerical regression: 1226 checks passed; static integration 145/145 modules, audit generated for 1207 theorem/lemma names. Historical regression suites skipped. These are not kernel certificates.
- The original manuscript and `Hartley/Targets.lean` remain byte-identical to V55.

The following V55 and older records are historical, not the current status.

# V55 — Full-paper formalization scope

The manuscript/source.tex is byte-identical to the manuscript uploaded on 3 December 2026. The aim is exact formalization of every mathematical claim, not only the principal theorems. The 34 labeled theorem/lemma/proposition/corollary/definition environments (31 results and 3 definitions) are tracked in coverage.csv. All entries are source-level statuses, not kernel certificates.

## V53–V55 (current source development)

- V53: `Hartley/Extensions/SpectralLocalization.lean` constructs positive-measure frequency neighborhoods, nonzero L2 indicator vectors, approximate eigenvectors, an actual bounded multiplier, and its exact essential-supremum norm candidate.
- V54: `Hartley/Extensions/SpectralConjugacy.lean` transports the multiplier through the existing weighted Hartley unitary; `hartleySpectrumAll_v54_candidate : Targets.HartleySpectrumAll` attempts every printed spectral clause, including adjoint, normality, norm, spectrum, and reciprocal-symbol resolvent.
- V55: `Hartley/Extensions/SharpLocalization.lean` attempts three sharp sqrt(2) L2-output endpoint constants using a point-mass symbol and full-space localization, then the existing finite-support density and scaling candidates. The two infinity-output constants and nonattainment/equality/collision clauses are not closed.
- Current inventory: 24 full-statement source candidates, 7 partial candidates, 0 open specifications, plus 3 definitions. All new declarations are uncompiled; no kernel verification or exact correspondence audit is claimed.
- `python3 scripts/test_v55_math.py` passed 1044 checks of physical box geometry, periodic multiplier transport, adjoints, normality, resolvents, localized witnesses and endpoint ratios. These numerical checks do not establish the infinite-dimensional statements or Lean correctness.
- The original manuscript and `Hartley/Targets.lean` are unchanged. The new expanded spectral target is in its own module. Remaining partial rows: Laplacian, Hartley/Wiener algebra, sharp constants, HY convolution, heat kernel, heat equation, wave equation.

## V51–V52 (historical source development)

- V51: `Hartley/Extensions/YoungInterpolationComplete.lean` develops the low-output-exponent bound using finite holomorphic trilinear pairings and explicit norming vectors. It chooses an admissible r=2 boundary triple by reciprocal-exponent geometry and uses the actual (1,1,1) endpoint on the other boundary. `interpolatedYoung_v51_candidate : Targets.InterpolatedYoung` covers all admissible exponents; `interpolatedYoung_pointwise_v51_candidate` targets the printed three-way minimum. No one-dimensional interpolation result is added as an assumption.
- V52: `Hartley/Extensions/HartleyMultiplierFull.lean` gives full-domain l1/l2 joint and mixed multiplier identities, the exact joint norm representation, symbol-supremum upper estimate, and the normalized point-mass equality direction for the mixed (1,2,2) inequality.
- Current inventory: 23 proof candidates, 8 partial candidates, 0 open specifications, plus 3 definitions. The remaining partial rows are Laplacian, Hartley/Wiener algebra, spectrum, sharp constants, HY convolution endpoints, heat kernel, heat evolution, wave evolution. These are source-level classifications only; all new declarations remain uncompiled.
- `python3 scripts/test_v52_math.py` independently exercises reciprocal geometry, normalized strip pairings, finite Young estimates, periodic multiplier identities, point-mass isometries and a proposed modulated finite interval witness. 3664 checks passed. The interval witness is not yet connected to a Lean sharp-constant proof. These regressions are not kernel certificates.
- Manuscript and original target declarations remain unchanged. Exact clause correspondence, successful pinned compilation and the axiom audit remain mandatory. Historical counts below are not current.

## V48–V50 (historical source development)

- V48: `FourierAlgebraComplete.lean` combines complete carrier, explicit convolution bilinearity, unit, contractivity, injective continuous-map homomorphism, positivity equality and inversion in `Targets.FourierBanachAll`. This is a full printed-clause source candidate using explicit operations rather than an overriding Mathlib algebra instance.
- V49: `PDEHilbertComplete.lean` provides the actual physical l2 convolution bounds, heat joint transform multiplier, wave real-valuedness, initial displacement, and wave l2 estimate.
- V50: `LaplacianHilbert.lean` provides finite generator convolution on arbitrary sequences and Fourier/joint Hartley l2 symbol identities.
- Current inventory: 22 proof candidates, 9 partial candidates, 0 open specifications, excluding 3 definitions. Still outstanding: Bessel equalities, differentiability and uniqueness, remaining sharp endpoint constants and equality classification, small-r bilinear interpolation, Hartley/Wiener theory, full operator spectrum, energy and Taylor clauses.
- `python3 scripts/test_v50_math.py` runs independent numerical periodic-grid regressions. These are not Lean verification. Lake remains unavailable locally; all new candidates require the pinned build and axiom audit. Historical counts below are not current.

## V36 mathematical additions

- `Hartley.Extensions.EndpointCompletion`: four distinct point-mass output lower bound, exact candidate joint and mixed constants at (1,1,1), mixed (1,2,2) candidate using the original Young constant and full-domain upper estimate, and a combined five-clause endpoint candidate (including existing (1,∞,∞)).
- `Hartley.Extensions.LaplacianShift`: translated delta membership and convolution, physical Fourier translation rule, scalar character identity, coordinate phase, Fourier linearity and finite superposition, and the actual Targets.LaplacianSymbol candidate on l1.
- `Hartley.Extensions.LaplacianRange`: zero, continuity and corner value of the symbol. Its full pointwise range is already a candidate in SpectralReduction.lean. The essential range and operator spectrum are not certified by pointwise range alone.
- Coverage updates also identify already present scaling, Fourier inversion/injectivity, and large-r interpolation candidates. These are not newly developed proofs.

## Main open mathematical obligations

| Manuscript item | Required remaining work |
|---|---|
| thm:symbol | kernel-check weighted lp estimate; l2 extension from l1, energy identity, self-adjointness, essential range, spectrum, exact operator norm, exponential semigroup, sixth-order Taylor remainder |
| prop:young-interpolation | V51 full source candidate; kernel and exact-clause audit pending |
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

## V45 additions

The heat kernel is approached by the positive nearest-neighbour jump measure and its absolutely convergent convolution-power series in the complete normalized ℓ¹ carrier. The new modules connect this construction to the original `heatKernel` through the actual Fourier transform and inversion. They supply full source candidates for `Targets.HeatSemigroup` and `Targets.HeatContraction` without assuming the kernel conclusions. The heat equation moves from open to partial; its differentiability, uniqueness and L² multiplier statement still need proof. The wave estimate remains conditional on kernel bounds and summability. Strict heat kernel positivity at every lattice point and the Bessel equality are not formalized by the numerical test. All declarations are uncompiled. The manuscript source is unchanged.

## V46–V47 additions

The strict positivity proof uses integer-coordinate reachability of the positive jump convolution powers; it does not rely on the still-open Bessel coefficient identity. The wave series uses the negative Laplacian itself, with norm bound 4d/h² and the exact scalar Taylor expansions. New candidates target `Targets.HeatKernelProperties` and `Targets.WaveBounds`, and the wave row is now partial rather than open. Full PDE evolution, uniqueness, Bessel I/J identities, realness of the wave kernels, Hilbert operator exponential, remaining Young constants and equality cases, Banach algebra packaging, Wiener and spectral theory remain outstanding. No theorem targets or manuscript equations were weakened or changed. All new declarations require compilation.
