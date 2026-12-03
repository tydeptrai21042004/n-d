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
  norm_num at H
  have Hsum : (∑' n, (‖f n‖ₑ : ℝ≥0∞) ^ (2 : ℝ)) < ⊤ := by
    by_contra! E
    rw [top_unique E, ENNReal.top_rpow_of_pos (by norm_num)] at H
    exact (lt_irrefl _ H)
  simp_rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    Real.rpow_natCast] at Hsum
  exact (ENNReal.summable_toReal Hsum.ne).congr (fun n => by simp)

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
    simp_rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_natCast]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) (seq_square_summable_candidate h hh f hf)).symm
  change ENNReal.ofReal ‖x‖ = _
  norm_num only [ENNReal.toReal_ofNat, Hsum]
  rw [← ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hh.le d) (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg (fun n => sq_nonneg _)) (by norm_num),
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
  (weightedSynthesis k h hh f hf).memLp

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
  simp only [physicalPartial, fourierPartial, unitHilbertKernel, phase_physical_scale, physicalDilation]

theorem physicalPartial_ae_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ) (hh : 0 < h)
    (s : Finset (Lattice d)) (f : Seq d) (hf : SeqMem h 2 f) :
    ((∑ n ∈ s, weightedCoefficients h hh f hf n • physicalKernelVector k h hh n : PhysicalL2 d h) :
      Frequency d → ℂ) =ᵐ[freqMeasure d h] physicalPartial k h s f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [physicalPartial] using (Lp.coeFn_zero ℂ 2 (freqMeasure d h))
  | @insert n s hn ih =>
    rw [Finset.sum_insert hn]
    filter_upwards [Lp.coeFn_add (weightedCoefficients h hh f hf n • physicalKernelVector k h hh n)
      (∑ j ∈ s, weightedCoefficients h hh f hf j • physicalKernelVector k h hh j),
      Lp.coeFn_smul (weightedCoefficients h hh f hf n) (physicalKernelVector k h hh n),
      physicalKernelVector_ae k h hh n, ih] with y ha hb hc hd
    rw [ha]
    change _ + _ = _
    rw [hb, hd]
    simp only [Pi.smul_apply, hc, smul_eq_mul, weightedCoefficients_apply, normalizedPhysicalKernel,
      physicalPartial, Finset.sum_insert hn, mul_add]
    have hs : (Real.sqrt (h^d) : ℂ) * (Real.sqrt (h^d) : ℂ) = (h : ℂ)^d := by
      exact_mod_cast Real.mul_self_sqrt (pow_nonneg hh.le d)
    rw [← hs]; ring

/-- Convergence over every finite exhaustion in the actual frequency L² norm. -/
theorem weightedSynthesis_partial_limit_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (hh : 0 < h) (f : Seq d) (hf : SeqMem h 2 f) :
    Tendsto (fun s : Finset (Lattice d) => freqNorm h 2
      (physicalPartial k h s f - weightedSynthesis k h hh f hf)) atTop (𝓝 0) := by
  have H := physicalSynthesis_hasSum_candidate k h hh (weightedCoefficients h hh f hf)
  have E := (tendsto_iff_edist_tendsto_zero).mp (show Tendsto
    (fun s : Finset (Lattice d) => ∑ n ∈ s, weightedCoefficients h hh f hf n • physicalKernelVector k h hh n)
    atTop (𝓝 (weightedSynthesis k h hh f hf)) from H)
  change Tendsto (fun s : Finset (Lattice d) => edist
    (∑ n ∈ s, weightedCoefficients h hh f hf n • physicalKernelVector k h hh n)
    (weightedSynthesis k h hh f hf)) atTop (𝓝 0) at E
  convert E using 1
  funext s
  rw [Lp.edist_def, freqNorm]
  apply eLpNorm_congr_ae
  filter_upwards [physicalPartial_ae_candidate k h hh s f hf] with y hy
  simp [Pi.sub_apply, hy]

end Hartley
