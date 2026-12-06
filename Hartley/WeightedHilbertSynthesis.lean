import Hartley.PhysicalHilbert

open MeasureTheory Filter
open scoped ENNReal BigOperators InnerProductSpace Topology
namespace Hartley

/-- From the actual weighted counting measure to square-summable coefficients. -/
theorem seq_square_summable_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 2 f) : Summable (fun n => ‖f n‖ ^ (2 : ℕ)) := by
  have hf1 := seqMem_one_of_weight h hh 2 f hf
  have H : seqNorm 1 2 f < ⊤ := hf1.2
  rw [seqNorm_one_count, count_norm_formula f 2 (by norm_num) (by norm_num)
    (count_aeStronglyMeasurable f)] at H
  norm_num only [ENNReal.toReal_ofNat] at H
  have Hsum : (∑' n, (‖f n‖ₑ : ℝ≥0∞) ^ (2 : ℝ)) < ⊤ := by
    by_contra! E
    have J := ENNReal.rpow_le_rpow E (show 0 ≤ (1/2 : ℝ) by norm_num)
    rw [ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)] at J
    exact (not_le_of_gt H) J
  have P (n : Lattice d) : (‖f n‖ₑ : ℝ≥0∞) ^ (2 : ℝ) =
      ENNReal.ofReal (‖f n‖ ^ (2 : ℕ)) := by
    rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f n))
      (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
  simp only [P] at Hsum
  exact (ENNReal.summable_toReal Hsum.ne).congr (fun n =>
    ENNReal.toReal_ofReal (sq_nonneg ‖f n‖))

noncomputable def weightedCoefficients {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 2 f) : CoefficientL2 d :=
  ⟨fun n => (Real.sqrt (h^d) : ℂ) * f n, by
    apply memℓp_gen
    have H := (seq_square_summable_candidate h hh f hf).mul_left (h^d)
    convert H using 1
    funext n
    norm_num [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (pow_nonneg hh.le d), Real.rpow_natCast]⟩

theorem weightedCoefficients_apply {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 2 f) (n : Lattice d) :
    weightedCoefficients h hh f hf n = (Real.sqrt (h^d) : ℂ) * f n := rfl

theorem weightedCoefficients_norm_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 2 f) : ENNReal.ofReal ‖weightedCoefficients h hh f hf‖ = seqNorm h 2 f := by
  let x := weightedCoefficients h hh f hf
  have H := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) x
  have E : ‖x‖ ^ (2 : ℕ) = h^d * ∑' n, ‖f n‖ ^ (2 : ℕ) := by
    calc
      _ = ∑' n, ‖x n‖ ^ (2 : ℕ) := by simpa [Real.rpow_natCast] using H
      _ = _ := by
        simp_rw [x, weightedCoefficients_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (pow_nonneg hh.le d), tsum_mul_left]
  rw [lattice_norm_finite h f 2 (by norm_num) (by norm_num) hh]
  have Hsum : (∑' n, (‖f n‖ₑ : ℝ≥0∞) ^ (2 : ℝ)) =
      ENNReal.ofReal (∑' n, ‖f n‖ ^ (2 : ℕ)) := by
    calc
      _ = ∑' n, ENNReal.ofReal (‖f n‖ ^ (2 : ℕ)) := by
        apply tsum_congr
        intro n
        rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f n))
          (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
      _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg ‖f n‖)
        (seq_square_summable_candidate h hh f hf)).symm
  change ENNReal.ofReal ‖x‖ = _
  norm_num only [ENNReal.toReal_ofNat, Hsum]
  rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hh.le d) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg (fun n => sq_nonneg _)) (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg hh.le d) _),
    ← Real.mul_rpow (pow_nonneg hh.le d) (tsum_nonneg (fun n => sq_nonneg _)), ← E]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

/-- This is a genuine L²-valued map, not the pointwise series on arbitrary l². -/
noncomputable def weightedSynthesis {d : ℕ} (k : HilbertKernel) (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 2 f) : PhysicalL2 d h :=
  physicalSynthesis k h hh (weightedCoefficients h hh f hf)

theorem weightedSynthesis_mem_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 2 f) :
    MemLp (weightedSynthesis k h hh f hf) 2 (freqMeasure d h) :=
  Lp.memLp (weightedSynthesis k h hh f hf)

theorem weightedSynthesis_norm_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 2 f) :
    freqNorm h 2 (weightedSynthesis k h hh f hf) = seqNorm h 2 f := by
  unfold freqNorm
  rw [← Lp.enorm_def, ← ofReal_norm_eq_enorm, weightedSynthesis, physicalSynthesis_norm_candidate,
    weightedCoefficients_norm_candidate]

/-- Exact finite partial sums of the physical kernels, not a quadrature discretization. -/
noncomputable def physicalPartial {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (s : Finset (Lattice d)) (f : Seq d) (y : Frequency d) : ℂ :=
  (h : ℂ)^d * ∑ n ∈ s, f n * unitHilbertKernel k n (physicalDilation h y)

theorem physicalPartial_fourier_candidate {d : ℕ} (h : ℝ) (s : Finset (Lattice d)) (f : Seq d) :
    physicalPartial HilbertKernel.fourier h s f = fourierPartial h s f := by
  funext y
  unfold physicalPartial fourierPartial
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  change f n * fourierKernel (phase 1 n (physicalDilation h y)) =
    f n * fourierKernel (phase h n y)
  change f n * fourierKernel (phase 1 n (fun j => h * y j)) = _
  rw [← phase_physical_scale h n y]

theorem physicalPartial_ae_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ) (hh : 0 < h)
    (s : Finset (Lattice d)) (f : Seq d) (hf : SeqMem h 2 f) :
    ((∑ n ∈ s, weightedCoefficients h hh f hf n • physicalKernelVector k h hh n : PhysicalL2 d h) :
      Frequency d → ℂ) =ᵐ[freqMeasure d h] physicalPartial k h s f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 (freqMeasure d h)] with y hy
    simpa only [physicalPartial, Finset.sum_empty, mul_zero, Pi.zero_apply] using hy
  | @insert n s hn ih =>
    rw [Finset.sum_insert hn]
    filter_upwards [Lp.coeFn_add (weightedCoefficients h hh f hf n • physicalKernelVector k h hh n)
      (∑ j ∈ s, weightedCoefficients h hh f hf j • physicalKernelVector k h hh j),
      Lp.coeFn_smul (weightedCoefficients h hh f hf n) (physicalKernelVector k h hh n),
      physicalKernelVector_ae k h hh n, ih] with y ha hb hc hd
    rw [ha, Pi.add_apply, hb, hd]
    simp only [Pi.smul_apply, hc, smul_eq_mul, weightedCoefficients_apply, normalizedPhysicalKernel,
      physicalPartial, Finset.sum_insert hn, mul_add]
    have hs : (Real.sqrt (h^d) : ℂ) * (Real.sqrt (h^d) : ℂ) = (h : ℂ)^d := by
      exact_mod_cast Real.mul_self_sqrt (pow_nonneg hh.le d)
    rw [← hs]; ring

/-- Convergence over every finite exhaustion in the actual frequency L² norm. -/
theorem weightedSynthesis_partial_limit_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (hh : 0 < h) (f : Seq d) (hf : SeqMem h 2 f) :
    Tendsto (fun s : Finset (Lattice d) => freqNorm h 2
      (physicalPartial k h s f - (weightedSynthesis k h hh f hf : Frequency d → ℂ))) atTop (𝓝 0) := by
  let G := weightedSynthesis k h hh f hf
  let A (s : Finset (Lattice d)) : PhysicalL2 d h :=
    ∑ n ∈ s, weightedCoefficients h hh f hf n • physicalKernelVector k h hh n
  have H : Tendsto A atTop (𝓝 G) :=
    physicalSynthesis_hasSum_candidate k h hh (weightedCoefficients h hh f hf)
  have J : Tendsto (fun s => A s - G) atTop (𝓝 (0 : PhysicalL2 d h)) := by
    simpa only [sub_self] using H.sub (tendsto_const_nhds : Tendsto (fun _ : Finset (Lattice d) => G) atTop (𝓝 G))
  have E : Tendsto (fun s => ‖A s - G‖ₑ) atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa using (continuous_enorm.tendsto (0 : PhysicalL2 d h)).comp J
  have eqNorm (s : Finset (Lattice d)) : freqNorm h 2
      (physicalPartial k h s f - (G : Frequency d → ℂ)) = ‖A s - G‖ₑ := by
    rw [freqNorm, Lp.enorm_def]
    apply eLpNorm_congr_ae
    filter_upwards [physicalPartial_ae_candidate k h hh s f hf, Lp.coeFn_sub (A s) G] with y hy hz
    change A s y = physicalPartial k h s f y at hy
    rw [hz, Pi.sub_apply, Pi.sub_apply, hy]
  change Tendsto (fun s => freqNorm h 2 (physicalPartial k h s f - (G : Frequency d → ℂ))) atTop (𝓝 0)
  simpa only [eqNorm] using E

end Hartley
