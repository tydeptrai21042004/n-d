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

# Hartley formalization — V60

Current status: 24/31 full-statement source candidates, 7 partial, no entirely open specifications. These are uncompiled source classifications, not formal verification. See `FULL_PAPER_SCOPE.md` and `coverage.csv` for remaining obligations.

New in V56–V60: all 11 sharp endpoint constants assembled as a candidate subtarget, pointwise nonattainment ingredients, Hartley algebra transport, Laplacian spectral core, Bessel coefficient reindexing, bounded heat/wave evolution and initial velocity. Full equality, Wiener, Bessel integral, all-exponent PDE and full Laplacian clauses remain partial. The previously developed V54 full spectral target is preserved.

Run the new regression with `python3 scripts/test_v60_math.py` (NumPy and SciPy). Run the actual Lean verification with `bash scripts/bootstrap.sh` then `FETCH_CACHE=1 RUN_REGRESSIONS=0 bash scripts/verify.sh`, or trigger `.github/workflows/lean-check.yml`. The CI configuration has not yet run. Check `results/build_status.json` and `results/verification.log`. The axiom report is generated only after a successful build. Local test: 1226 numerical checks passed; Lake unavailable (exit 2).

Historical README records follow.

# Multidimensional Hartley Analysis — V55

Companion Lean 4 development for *Multidimensional h-Fourier and h-Hartley transforms and convolution operators on the time scale T_h^d*.

**Status: integrated source candidates; NOT kernel verified.** V55 adds a full spectral proposition candidate and three sharp L2-output endpoint candidates. These are uncompiled proof candidates, not certified results. See `FULL_PAPER_SCOPE.md`.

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

## V47 development (historical)

- **V46:** `Hartley.Extensions.HeatStrictPositive` uses strictly positive signed unit steps, integer induction, and finite-coordinate spanning to prove reachability. A positive term in the summable Poisson series yields a candidate for strict positivity of the actual inverse-Fourier kernel. `heatKernelProperties_v46_candidate : Targets.HeatKernelProperties` has no assumed kernel properties. The Bessel identity is still open.
- **V47:** `Hartley.Extensions.WaveSeries` constructs powers of the actual negative lattice Laplacian in the complete normalized `lp` carrier. The even/odd factorial series are dominated by the hyperbolic cosine and sine series; continuous Fourier evaluation and inversion connect the sums to the manuscript kernels. `waveBounds_v47_candidate : Targets.WaveBounds` uses the original hypotheses, not additional kernel assumptions. Evenness and mixed Hartley representation are separate candidates. `LaplacianReflection` adds the reflection commutation and joint Hartley symbol on l1.
- Coverage: 21 proof candidates, 10 partial candidates, 0 open specifications (31 labelled results). The heat and wave rows remain partial: Bessel equalities, Banach-space evolution and uniqueness, Hilbert-space links and other clauses still need proof. The zero-open classification means every result has some development, not full formalization.
- Run `python3 scripts/test_v47_math.py` for independent exact walk counts and numerical power-series regression. 3075 checks passed. The tests are not Lean verification.
- A genuine pinned Lean v4.24.0 build and axiom audit remain mandatory. Lake is unavailable in the local environment, so no newly added proof is claimed accepted by the kernel. See `coverage.csv` for the current obligations. Historical entries below describe earlier versions only.

## V45 development

- New `HeatKernelSeries.lean`: actual weighted ℓ¹ Poisson convolution-power construction, Fourier symbol and mass, evenness, nonnegativity, semigroup and contraction candidates. No additional axioms or placeholders.
- New `HeatConsequences.lean`: heat initial value, mixed-product equality, positivity and mass conservation; Laplacian jump identity; conditional wave bound.
- `heatContraction_v45_candidate : Targets.HeatContraction` and `heatSemigroup_v45_candidate : Targets.HeatSemigroup` target the unchanged original propositions. These are uncompiled candidates. Full heat-equation differentiability, uniqueness, strict kernel positivity, Bessel identities and wave-kernel summability remain open.
- `scripts/test_v45_math.py` independently tests truncated infinite-lattice heat series, mass, Fourier symbol, Bessel formula numerically, evenness, semigroup and norm contractions. It does not verify Lean.
- The source-level classification is 21 proof candidates, 9 partial candidates, and 1 open partial specification, excluding 3 labelled definitions. No theorem has been newly kernel-certified.

## Build and verify (Linux / WSL / Kaggle)

```bash
bash scripts/bootstrap.sh  # first setup; requires network
bash scripts/verify.sh     # subsequent full verification
```

Lean and Mathlib are pinned to v4.24.0. The root imports every local module in dependency order. `scripts/integration.py` rejects missing modules, unresolved local imports and cycles before building. If new modules are added, regenerate the root with `python3 scripts/integration.py --write-root` and rerun verification. `lake build Hartley` must succeed, then all named theorem candidates must pass the axiom audit. The audit rejects missing, duplicated or unexpected records and unauthorized axioms. It permits only `propext`, `Classical.choice`, and `Quot.sound`. The source audit is a static inventory of the repository's named theorem/lemma declarations, not a completeness proof for arbitrary Lean declarations.

Results: `results/integration.json`, `results/static_coverage.json`, `results/regression.log`, `results/verification.log`, `results/build_status.json`, and (only after the corresponding phase runs) `results/axioms.log` and `results/axiom_audit.json`. The status file records the phase and pass flags separately. A full build and clean named-theorem audit are necessary but not sufficient to certify the entire manuscript.

For an isolated failing module: `bash scripts/check_module.sh Hartley.FrequencyMeasure` (replace the module name with the first actual failure). Do not remove modules, insert placeholders, or weaken hypotheses to obtain a green build. `coverage.csv` now identifies several expanded targets; `PROOF_CANDIDATE` means a source proof candidate, not a verified manuscript clause. Remaining open statements, exact statement correspondence and application results still require review.

## Historical development notes (V11–V34)

The following notes record earlier milestones and may describe obligations subsequently addressed by later candidates. The current integration report and coverage table supersede historical counts.

## Architecture

- `Algebra`: complex coefficients, involutive mixing, Bracewell identities, generic algebra transport.
- `Lattice`: indexed lattice, weighted counting/box measures, norms, transforms and inverse integrals.
- `Convolution`: independent direct series and transported definitions (their equivalence is an open goal).
- `FrequencyCompression`: additive integer encoding, phase identity and pushforward definition.
- `Reconstruction`: finite row sharpness, rounding and nested refinement induction, exact rational calculation.
- `Applications`: Laplacian, symbol, Bessel series, heat/wave kernels and finite transforms.
- `Targets`: open specifications of major manuscript theorems, **not proofs**. Some specifications capture only portions of compound results; see coverage.csv for missing clauses.
- `Audit/Axioms.lean`: all implemented theorem candidates audit.
- `coverage.csv`: all 34 labelled definitions/results, with status and remaining obligations.

## Development order

1. Compile every module and repair API issues. Keep the mathematical definitions unchanged unless a demonstrated mismatch requires a correction.
2. Establish weighted ℓᵖ normalization, finite-support density, and the torus Fourier orthonormal basis; connect the L² transform with the ℓ¹ series.
3. Prove interpolation or an appropriate alternative, the exact reflection norms and full operator representation.
4. Prove eventual integer encoding injectivity, finite pushforward convolution laws, torus convergence, and mixed-norm tensorization. Discharge the dimension invariance and sharp Young targets, including ∞ endpoints.
5. Establish sharp norm witnesses, strict inequalities, algebra and spectrum, including Wiener invertibility. Reprove cited results where no formal library theorem exists.
6. Verify Bessel identities, bounded Banach-space ODE solutions and semigroup estimates.
7. Establish finite periodic orthogonality, all finite sharp transform/inverse constants, sparse sharpness, and closed-loop finite sup-norm formulation.
8. Replace open specifications by proofs of their exact statements, extend incomplete specs, and audit all manuscript theorem dependencies. Formalize the minimax and midpoint auxiliary claims and remarks where mathematically substantive. Numerical dataset experiments are separate from theorem verification; actual software/float verification is also separate.

Acceptance criteria: all theorem clauses represented and proved; pinned project builds; no `sorryAx` or unauthorized axioms; exact manuscript hypotheses and constants preserved; reproducible results. A green build of V11 alone does not satisfy the full-paper criteria.

## V2 additions (uncompiled candidates)

- `ReflectionTensor`: general reverse-fold inverse, coordinate commutativity, even fixed-point criterion.
- `EncodingInjectivity`: explicit common bound `2 * digitBound s + 1`, bounded-digit induction; avoids polynomial-root dependencies.
- `FiniteTransport`: recovery on injective support and finite atomic pair sums for both Hartley products; the bridge to the actual convolution and norm preservation remains open.
- `WeightedMatrix`: global maximizing row and sign witness, sparse row inequality, midpoint quantization, preservation of previously reconstructed samples.
- `scripts/audit.py`: audit every declared theorem; only standard Lean axioms permitted; fail closed if output is missing.

V2 has not been compiled: no Lean/Lake in the environment and GitHub DNS unavailable. Source-level changes are not kernel verified. Run `bash scripts/verify.sh` using an existing setup, or `bash scripts/bootstrap.sh` only for initial installation. The exact mathematical specifications are still incomplete; in particular general interpolation, torus convergence, tensorization of norms, and PDE theory remain open.

## V3 additions (uncompiled candidates)

- `FiniteNorms`: weighted finite p-moments, finite p-norm and uniform-bound preservation under injective pushforward; finite weighted l1 endpoint; two-point reflection energy.
- `FiniteTransforms`: actual trigonometric kernel conversion, finite support series bridge, compression curve identity.
- `FiniteConvolution`: injective reindexing of arbitrary finite pair kernels, direct Fourier convolution bridge, simultaneous support encoding.
- `AnalyticReduction`: eventual nonzero frequencies, finite character-moment transfer conditional on each character moment identity, limit and supremum transfer.

These are not complete proofs of the manuscript's general results. V2.1 kernel build/API repair is still blocked: no Lean/Lake and GitHub DNS resolution failed. V3 finite p-norm results are defined using finite real sums; the bridge to the measure-theoretic `seqNorm` is still open. Neither interpolation nor Plancherel nor torus integration has been established. V8's Fourier pair formula is a partial candidate; the direct-series Hartley and mixed pushforward statements and measure-norm equality are still open. All new lemmas are included in the generated audit.

- `OutputCompression`: generic finite signed-pair pushforward and input compression; simultaneous eventual compression for the four output locations of both Hartley convolution products. Direct-series identification is still required.

### V3 validation in creation environment

`python3 scripts/test_finite_math.py` passed 320 finite convolution cases (small Gaussian-integer inputs, dyadic coefficients, exact for these test values). These tests independently check the direct versus atomic formula, finite compression and magnitude preservation; they are not Lean checks. `scripts/verify.sh` exited 2 because Lake is missing. Static coverage and generated dependency audit passed preparation only; no axiom log was produced.

## V4 additions (uncompiled proof candidates)

- `SignedSeries.lean`: explicit signed-location preimages and supported lookup; direct finite Hartley and mixed convolution series agree with the signed-pair product, including the h^d normalization.
- `FiniteYoungRatio.lean`: output set image equality, counting-moment ratio preservation, coordinate axis embedding and two-way dimension invariance of the finite atomic supremum for arbitrary coefficients. `atomicYoungConstant_dimension` is not yet `Targets.DimensionFreeYoung`: the equivalence to measure-theoretic `K`, arbitrary h, p=∞, and extension to all sequences are open.
- `FourierAlgebra.lean`: phase/kernel additivity, elementary kernel bound, finite character pair-sum Fourier factorization and finite-to-tsum counting-moment bridge. Fourier orthogonality, completeness, Plancherel and interpolation remain open.

All statements above are source candidates, not kernel-checked results. The finite ratios use arbitrary functions evaluated only on finite sets; no claim is made about arbitrary non-finitely-supported sequences. The manuscript and original target definitions are unchanged.

V4 retains the priority of V2.1: a successful Lean build and axiom audit are required before any proof is marked verified. The audit covers all declared theorem candidates, but does not imply all paper theorems are proved.

### V4 validation in creation environment

- `test_v4_math.py`: 360 finite signed-product cases passed (including an arbitrary complex coefficient system).
- `test_finite_math.py`: 320 previous regression cases passed.
- Static coverage: 31 results and 3 definitions tracked; 1,840 Lean source lines; 116 theorem candidates listed in the generated audit.
- Shell script syntax checks passed. `verify.sh` exited 2 because Lake is not installed; no Lean build or kernel audit was performed. GitHub DNS was also unavailable when checked.

## V5 additions (uncompiled candidates)

- `CountingNorms`: actual `eLpNorm` formulas for counting and positively weighted lattice measures, finite-support moment bridge in ENNReal, and injective compression for every nonzero exponent including infinity. This is the measure-theoretic bridge that was missing in V4; the general weighted embedding inequality is not yet proved.
- `SummableTransforms`: absolute summability and pointwise Fourier bound on norm-summable inputs, Hartley kernel bound, absolute Hartley summability, series conversion and reflection reindexing, and candidate for the actual joint operator representation on absolutely summable inputs. MemLp identification, uniform convergence, and the separable transform are still open.
- `MeasureYoung`: exact counting-norm ratios on supported inputs, compression and reverse embedding, and identification with `Targets.K` for the original Hartley and mixed direct series at h=1. The two dimension-invariance candidates `K_H_dimension_one` and `K_HF_dimension_one` include infinite exponents. This is NOT full `Targets.DimensionFreeYoung`: scaling for arbitrary h, full-space extension and verification are still open.

The new manuscript upload matched the previous source exactly. Lean/Lake remain unavailable locally and GitHub name resolution failed. Mathlib documentation was consulted for API design, but the installed/pinned v4.24.0 signatures could not be tested. No new proof is certified. Run `scripts/bootstrap.sh` on an internet-enabled machine and use its log for API repairs. Coverage and audit do not count open target definitions as proofs. No changes were made to the paper.

## V6 additions (uncompiled proof candidates)

- `YoungScaling`: weighted `eLpNorm` scaling, complex scalar homogeneity, direct convolution scaling, cancellation in extended-real norm ratios, and the finite-support `Targets.K` dimension equality at arbitrary positive h. `Targets.KFull` equality is still open.
- `EvenConvolution`: absolute convergence for summable first factor and bounded second factor, reflection reindexing and cancellation of the direct Hartley convolution series.
- `SequenceEmbedding`: counting-coordinate bounds, general counting p-to-q inequality, weighted inequality, and weighted `MemLp` to summable bridge; applications to the joint Hartley representation and even kernel lemma. The equality characterization and sharpness of the embedding remain open.
- Reviewed selected API signatures using the pinned Mathlib v4.24.0 source (not a compiler check). Simplified two earlier `CountingNorms` proof scripts.

V6 still needs compilation and API repair. No claims of completed kernel verification are made. General Young inequality, infinite-input sharp constant extension, Fourier orthogonality/Plancherel, interpolation, and the later analytical/application theorems remain open.


## V7 additions (uncompiled proof candidates)

- `YoungConvergence`: invariance of counting norms under bijections, admissible exponents imply the required conjugate embedding, and absolute summability by Mathlib Hölder (`MemLp.mul'`) after each of the four signed affine reindexings.
- `YoungExtension`: finite support cutoffs and norm monotonicity; positive and finite norms of nonzero finitely supported inputs; finite-output norm limit principle (including infinity); explicit finite preimage support construction, convergence of the cutoff convolution, all-domain signed-series identities, and the equality `KFull = K` for the actual Fourier, Hartley and mixed signed convolutions.
- `dimensionFreeYoung_candidate : Targets.DimensionFreeYoung` is a full-statement proof candidate for the finite and full-space sharp-constant identities of the manuscript. It depends on the V5/V6 actual measure-norm compression and scaling proofs and the new convergence proofs, not on postulated density at infinity or on the target itself. Since constants are defined in ENNReal, finiteness and the numerical Young upper bounds remain separate open obligations.
- Added GitHub Actions workflow `.github/workflows/verify.yml` to run the pinned Lean build and axiom audit on an internet-enabled runner; the workflow has not yet been executed. Download its diagnostics artifact even on failure.

### V7 mathematical strategy

For finite output set T and finite first-input set S, retain second-input indices `needed S T = {preimage(j,x,z) | j in Fin 4, x in S, z in T}`. On T the finite-input convolution is exactly the partial sum over S. Both input norms are bounded by their original norms. For admissible exponents Hölder supplies convergence as S increases. Finite output moments inherit the uniform bound by continuity and the full counting norm is recovered by the supremum over finite output sets; at infinity use individual coordinates. This gives the full-space reduction without assuming finite-support density in the sup norm.

### V7 validation

- 720 new output-local cutoff cases (480 random finite examples and 240 constant infinite-second-input cases). Finite dyadic complex sum identities are exact in these tests; norm comparisons use floating-point tolerance. All passed. Previous 680 regression cases also passed. These tests are not formal verification.
- Static coverage: 31 mathematical results and 3 definitions; 2 full-statement proof candidates, 13 partial candidates, 7 open specifications, 8 open partial specifications, 1 open design. 186 theorem declarations included in the generated audit. 2,976 Lean source lines (including entry module). No explicit proof placeholders/custom axioms detected by the static scanner.
- Selected Mathlib v4.24.0 API signatures checked against source: `MemLp.mul'`, `ENNReal.HolderTriple`, `ENNReal.div_le_iff`, `ENNReal.le_div_iff_mul_le`, `ENNReal.continuous_rpow_const`, `ENNReal.rpow_inv_le_iff`. No actual elaboration or compilation test was possible.
- `scripts/verify.sh` exited 2 because Lake is unavailable. No kernel axiom log was produced. The complete project is not self-contained offline.

Priority remains compiling the entire codebase, then proving the sharp Fourier Young bound (including finiteness), interpolation, orthogonality/Plancherel, and the remaining manuscript results. No changes to the original manuscript or the definitions of K/KFull were made.

## V8 — Direct Young inequality via weighted AM–GM

New modules:

- `Hartley/YoungAMGM.lean`: a normalized three-factor Hölder argument from Mathlib's `Real.geom_mean_le_arith_mean3_weighted` (signature inspected at v4.24.0), a zero-overlap-safe power splitting argument, finite row/matrix bounds, injective mass reindexing, and `finite_complex_young_normalized` for actual finite complex convolution sums. For finite admissible positive real exponents, set α=1/p−1/r, β=1/q−1/r, γ=1/r. Normalize A(x)=|f(x)|^p/M and B(y)=|g(y)|^q/N. On an output row z of positive overlap c(z)=Σ A(x)B(z−x), apply weighted AM–GM to A(x), B(z−x), A(x)B(z−x)/c(z), then sum. This gives normalized convolution amplitude ≤ c(z)^γ. Zero-overlap rows are handled separately. Summation over z gives the finite normalized r-moment bound since Σ c(z) ≤ 1. No interpolation theorem is assumed. The complex finite-sum theorem has positive input moments and explicitly assumes p≤r and q≤r (these follow from the admissibility relation for the manuscript exponents).
- `Hartley/YoungWitness.lean`: unit point mass counting norm for every nonzero extended exponent, direct-series convolution of two unit point masses, and `K_F_lower_one` / `KFull_F_lower_one` for the actual manuscript definitions and every positive lattice spacing, using V6 scaling and V7 extension.

**What remains:** the normalized finite complex moment upper bound is not yet connected to the actual `eLpNorm` and `Targets.K` definitions. Zero-input cases, the separate r=∞ upper bound, the actual weighted full-space Fourier Young inequality, and Fourier factorization are open. Consequently finite-valued Hartley Young constants and their sharp endpoint upper bounds are also open. Riesz–Thorin remains open for the transform theory. No additional complete manuscript theorem is claimed.

V8 validation: 609 new numerical cases (525 finite complex Young cases and 84 point-witness scaling cases) pass. The zero-overlap output and the finite p=1 or q=1 cases are included. 1,400 earlier regression cases pass. Total 2,009 cases; these are sanity checks, not kernel proofs. 3,290 Lean source lines and 199 audited theorem candidates; 31 mathematical results and 3 labelled definitions tracked. `scripts/verify.sh` exits 2 because Lake is not installed. No compiler or kernel audit success is claimed. The original manuscript is unchanged. The GitHub workflow now also runs the V8 regression script.

Priority 0 remains a real pinned Lean build and API repair. Next bridge finite moments to counting `eLpNorm`, complete the r=∞ bound, apply scaling and V7 finite-output extension to the actual `Targets.FourierYoung` inequality, and then prove the uniform Hartley/Hartley–Fourier bound of 2. Do not assume the desired bound as an axiom.


## V9 — Sharp Fourier Young norm and finite Hartley constants

Current additions (uncompiled):

- `YoungSharp`: explicit finite real moment to counting-measure `eLpNorm` bridge; support sumset and normalized-to-unnormalized norm conversion; admissibility implies both inputs finite when output is finite; direct finite-exponent inequality from V8; separate extended Hölder proof for infinite output, including the (1,∞,∞) and (∞,1,∞) endpoints. `K_F_eq_one`, `KFull_F_eq_one`, `fourier_young_bound`, `fourierYoung_candidate : Targets.FourierYoung` combine this with V6 scaling and V7 finite-output extension. Zero inputs in the full-domain inequality are handled by V7. The Fourier factorization clause of the manuscript's proposition remains open, so the coverage row is still partial.
- `HartleyYoungBound`: both direct signed-series products expanded into four ordinary Fourier convolutions of reflected inputs, with coefficients of modulus 1/2. Reflection norm preservation plus triangle inequality yields `hartley_young_two` and `KFull_H_HF_le_two`. These are proof candidates for finiteness of the original constants, not sharpness of 2 at every exponent. Sharper interpolation-dependent bounds and endpoint witnesses remain open.
- `test_v9_math.py`: weighted finite examples and reflected expansions across all listed exponents, including zero inputs and infinity. Independent numerical tests, not Lean proofs.

The original manuscript and target definitions are unchanged. Selected API signatures were inspected in Mathlib v4.24.0 (`CompareExp.lean`, `TriangleInequality.lean`, `Holder.lean`, `Pow/NNReal.lean`); the source has not been elaborated. Priority 0 is still compiling the whole repository. Next: Fourier factorization, endpoint sharpness, uniform transform convergence, orthogonality and Plancherel. Do not claim full manuscript formalization or a successful kernel audit from static checks.

V9 validation in creation environment: 1,944 new numerical cases plus 2,009 previous cases all passed (3,953 total); observed maximum finite test ratios were 1, 2 and 2 respectively for Fourier, Hartley and mixed convolutions. Static audit generated for 221 theorem candidates; 3,726 Lean source lines; 31 manuscript mathematical results and 3 definitions tracked. The coverage status counts remain unchanged because Fourier factorization and other compound clauses are still open. `scripts/verify.sh` exited 2 before compilation (Lake missing). Shell syntax checked. The `results/` directory contains only local static/build status diagnostics, not a successful kernel log.

## V10 — Fourier factorization and sharp infinite endpoint

New modules (proof candidates, not compiled):

- `SeriesFactorization`: absolute summability of products on a product index type; explicit bijection `(z,m) ↔ (m,z−m)`; character convolution factorization; the actual weighted Fourier convolution theorem; commutativity, normalized delta identity and l1 closure; inverse joint conversion, Bracewell product and even-kernel transform formula. `fourierYoung_with_factorization_candidate` includes the norm bound, sharpness, membership, absolute convergence and factorization. `evenKernel_with_transform_candidate` combines the direct equalities with the transform clause. Associativity, Fourier inversion and injectivity, and the full Banach algebra structure still need proofs.
- `SharpEndpointWitness`: four-point finite extremizers for both direct convolutions at `(1,∞,∞)`, with exact counting supremum norm, explicit output value 2, sharp constant upper/lower comparison and arbitrary-h scaling. These are only two of the sharp endpoint cases in the paper. The constant-axis input is an equally valid alternative to the paper's first-coordinate witness.
- `test_v10_math.py`: 1,386 additional independent regression checks, including weighted Fourier and Bracewell identities, even kernel product, normalized delta, commutativity and sharp endpoint witnesses, in dimensions 1–3. All pass; previous 3,953 checks also pass (5,339 total). These are finite numerical checks, not kernel proofs.

Static coverage: 31 mathematical results and 3 labelled definitions, with 4 full-statement proof candidates, 13 partial candidates, 7 open specifications, 6 open partial specifications and 1 open design. There are 4,078 Lean source lines and 248 audited theorem candidates. The original manuscript and target definitions remain unchanged. The build script exited with status 2 before any compilation because Lake is missing; GitHub DNS resolution failed locally. Selected API signatures for Fubini and nonnegative product summability were checked in Mathlib v4.24.0 source (`Topology/Algebra/InfiniteSum/Constructions.lean`, `Ring.lean`, `Real.lean`). No successful kernel verification is claimed. The GitHub workflow includes the new numerical tests.

Next priority: obtain a real pinned Lean build and repair API/proof errors; then prove Fourier associativity, uniform convergence, continuity, orthogonality and Plancherel, the remaining sharp endpoints, and separable operator representation. All remaining manuscript coverage obligations are tracked in coverage.csv.

## V11 — Convolution associativity, uniform series and normalized-torus Plancherel

New proof candidates (not compiled):

- `UniformTransforms`: summable uniform majorants for the actual weighted Fourier series; continuity of the joint and separable Hartley transforms; separable kernel bound `(sqrt 2)^d`; exact weighted l1 norm formula; `fourierBasic_candidate` for the existing partial target; physical coordinate period `2π/h`. Separation of variables and the box-measure orthogonality clause remain open.
- `SeriesAssociativity`: absolute double summability, explicit bijective reindexing, weighted convolution associativity, complete `Targets.FourierAlgebraLaws` candidate, complex mass multiplicativity. Banach algebra completeness, positivity equality and Fourier inversion/injectivity remain open.
- `TorusBasis`: normalized Haar probability measure on the quotient unit torus, Mathlib's actual multidimensional Fourier Hilbert basis, coefficient/synthesis isometric equivalence, L2 series and Parseval. The change of variables to the manuscript's `freqMeasure d h`, negative-frequency convention and weighted lattice identification are still open. This is not a proof of `Targets.FourierL2`.
- `test_v11_math.py`: 1,332 new finite mathematical checks for associativity, mass, coordinate periods, bounds and alias-free finite Parseval. Together with 5,339 prior checks, 6,671 passed. These tests do not establish kernel correctness.

Pinned Mathlib source inspected: `Mathlib/Analysis/Normed/Group/FunctionSeries.lean`, `Mathlib/Analysis/Fourier/AddCircleMulti.lean`, and `Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean` at tag v4.24.0. The theorem candidates have not been elaborated. Static coverage: 4,371 Lean source lines, 274 theorem candidates, 31 mathematical results (4 full-statement candidates, 14 partial candidates, 6 open specs, 6 open partial specs, 1 open design), 3 labelled definitions. The local verification script exits 2 before compilation because Lake is unavailable. No complete manuscript theorem is newly claimed. The GitHub Actions workflow runs all regression scripts before the actual Lean build.

Next: obtain a real build and fix all errors; prove the weighted quotient-torus/frequency-box measure bridge and identify Fourier synthesis with the manuscript's negative-exponential series; then derive Hartley L2 inversion and develop the remaining interpolation and torus compression results.

## V12 — Separable operator representation and exact reflection energy

New proof candidates (not compiled):

- `SeparableOperator`: bounded hybrid kernels with Fourier factors on the unprocessed coordinates and cas factors on the processed coordinates. Absolute summability and involution reindexing transfer each reflection mixture from the coefficients to the kernel. Induction along the actual coordinate list yields `sep_operator_l1` and the combined `operatorRepresentation_candidate : Targets.OperatorRepresentation`, covering both actual weighted l1 series identities.
- `ReflectionEnergy`: sum the exact two-point energy identity over an involution, reindex and cancel the finite positive factor two in ENNReal. The resulting nonnegative-sum equality yields weighted `eLpNorm` preservation at p=2 for phi, phiInv, tensorPhi, tensorPhiInv, including their original l2 domain membership. This is the sequence-side isometry, not a full proof of Fourier/Hartley Plancherel on the frequency box.
- `SeparableConvolution`: absolute summability and weighted l1 closure for both reflection operators and inverses, separable convolution closure and factorization, and physical-frequency scaling for all three actual transforms. The measure substitution and sharp norm scaling are still open.
- `test_v12_math.py`: 2,016 additional finite numerical checks of operator representations, energy, inversion, separable factorization and pointwise scaling across dimensions 1–4 and positive spacings 0.25, 1, 2. All pass. The previous 6,671 numerical checks also pass. Numerical checks are not Lean proofs.

The original manuscript and existing mathematical targets are unchanged. Selected pinned Mathlib v4.24.0 signatures were checked in `Algebra/BigOperators/Group/Finset/Basic.lean`, `Analysis/Complex/Norm.lean`, `Topology/Instances/ENNReal/Lemmas.lean`, and `Data/ENNReal/Operations.lean`. Local `scripts/verify.sh` exits 2 before compilation (Lake missing). No theorem is newly claimed kernel-verified. Four manuscript full-statement candidates remain, with 16 partial candidates, 4 open specifications, 6 open partial specifications and 1 open design. Priority 0 remains a genuine Lean build and repair. Next mathematical priorities: weighted box/torus measure identification, Fourier and Hartley L2 synthesis/inversion, all-exponent reflection norms, and the remaining joint/mixed convolution factorization clauses.

### V40: cyclic orthogonality and concentrating witnesses

New source-level proof candidates for cyclic character sums, the joint and separable finite Gram identities, finite inversion, normalized squared-moment Parseval, and actual finite Fourier/Hartley preimages of the manuscript's concentrating polynomial. General finite sharp norms, endpoint moment identities, nonattainment and full kernel verification remain open. See `FULL_PAPER_SCOPE.md`. Run `python3 scripts/test_v40_math.py` for the independent numerical checks. These checks are not Lean proofs.
