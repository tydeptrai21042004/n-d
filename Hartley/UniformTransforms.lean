import Hartley.SeriesFactorization

open scoped BigOperators ENNReal
open Filter MeasureTheory
namespace Hartley

/-- The real phase is continuous in frequency. -/
theorem phase_continuous {d : ℕ} (h : ℝ) (n : Lattice d) :
    Continuous (phase h n) := by
  unfold phase
  fun_prop

theorem fourierKernel_continuous : Continuous fourierKernel := by
  unfold fourierKernel
  fun_prop

/-- Incorporate the lattice weight into each summand before applying the M-test. -/
theorem weighted_fourier_term_norm {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Seq d) (n : Lattice d) (y : Frequency d) :
    ‖(h : ℂ)^d * (f n * fourierKernel (phase h n y))‖ = h^d * ‖f n‖ := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh,
    norm_mul, fourierKernel_norm, mul_one]

theorem fourier_uniform {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : Summable (fun n => ‖f n‖)) :
    TendstoUniformly (fun s : Finset (Lattice d) => fourierPartial h s f)
      (fourier h f) atTop := by
  have H := tendstoUniformly_tsum (f := fun n y => (h : ℂ)^d *
      (f n * fourierKernel (phase h n y))) (hf.mul_left (h^d))
      (fun n y => le_of_eq (weighted_fourier_term_norm h hh f n y))
  change TendstoUniformly
    (fun (s : Finset (Lattice d)) (y : Frequency d) =>
      (h : ℂ)^d * ∑ n ∈ s, f n * fourierKernel (phase h n y))
    (fun y => (h : ℂ)^d * ∑' n, f n * fourierKernel (phase h n y)) atTop
  simpa only [Finset.mul_sum, tsum_mul_left] using H

theorem fourier_continuous {d : ℕ} (h : ℝ) (_hh : 0 < h) (f : Seq d)
    (hf : Summable (fun n => ‖f n‖)) : Continuous (fourier h f) := by
  unfold fourier
  apply continuous_const.mul
  apply continuous_tsum (u := fun n => ‖f n‖) _ hf
  · intro n y
    simp only [norm_mul, fourierKernel_norm, mul_one, le_refl]
  · intro n
    exact continuous_const.mul (fourierKernel_continuous.comp (phase_continuous h n))

/-- Exact weighted l1 norm for absolutely summable coefficients. -/
theorem seqNorm_one_real_sum {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : Summable (fun n => ‖f n‖)) :
    seqNorm h 1 f = ENNReal.ofReal (h^d * ∑' n, ‖f n‖) := by
  rw [seqNorm_weight h hh 1, seqNorm_one_count, eLpNorm_one_eq_lintegral_enorm,
    lintegral_count]
  have H : (∑' n, (‖f n‖ₑ : ℝ≥0∞)) = ENNReal.ofReal (∑' n, ‖f n‖) := by
    simp_rw [← ofReal_norm_eq_enorm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg (f n)) hf).symm
  rw [H]
  simp only [Targets.reciprocal, inv_one, ENNReal.toReal_one, ENNReal.rpow_one]
  rw [ENNReal.ofReal_mul (pow_nonneg hh.le d)]

/-- The exact existing FourierBasic specification (not yet all clauses of the paper). -/
theorem fourierBasic_candidate : Targets.FourierBasic := by
  intro d h f hh hf
  have hs := seqMem_one_summable h hh f hf
  refine ⟨fun y => (fourier_absolute h f hs y).of_norm,
    fourier_uniform h hh f hs, fourier_continuous h hh f hs, ?_⟩
  intro y
  rw [seqNorm_one_real_sum h hh f hs]
  exact ENNReal.ofReal_le_ofReal (fourier_l1_bound h hh f hs y)

/-- Joint transform continuity follows from its genuine Fourier conversion. -/
theorem joint_continuous {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) : Continuous (jointHartley h f) := by
  have hs := seqMem_one_summable h hh f hf
  have H : jointHartley h f = fun y => a * fourier h f y + b * fourier h f (-y) :=
    funext (joint_series_conversion h f hs)
  rw [H]
  exact (continuous_const.mul (fourier_continuous h hh f hs)).add
    (continuous_const.mul ((fourier_continuous h hh f hs).comp continuous_neg))

/-- Bound the actual separable kernel, not a joint-phase substitute. -/
theorem sep_kernel_norm_bound {d : ℕ} (h : ℝ) (n : Lattice d) (y : Frequency d) :
    ‖∏ j, (cas (h * (n j : ℝ) * y j) : ℂ)‖ ≤ (Real.sqrt 2)^d := by
  rw [norm_prod]
  calc
    _ ≤ ∏ _j : Fin d, Real.sqrt 2 := by
      apply Finset.prod_le_prod
      · intro j hj; exact norm_nonneg _
      · intro j hj
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact cas_abs_bound _
    _ = _ := by simp

theorem sep_absolute {d : ℕ} (h : ℝ) (f : Seq d)
    (hf : Summable (fun n => ‖f n‖)) (y : Frequency d) :
    Summable (fun n => ‖f n * ∏ j, (cas (h * (n j : ℝ) * y j) : ℂ)‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hf.mul_right ((Real.sqrt 2)^d))
  intro n
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (sep_kernel_norm_bound h n y) (norm_nonneg _)

theorem sep_continuous {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) : Continuous (sepHartley h f) := by
  unfold sepHartley
  apply continuous_const.mul
  apply continuous_tsum (u := fun n => ‖f n‖ * (Real.sqrt 2)^d) _
    ((seqMem_one_summable h hh f hf).mul_right _)
  · intro n y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (sep_kernel_norm_bound h n y) (norm_nonneg _)
  · intro n
    apply continuous_const.mul
    unfold cas
    fun_prop

/-- A frequency-coordinate shift by one physical period. -/
noncomputable def periodShift {d : ℕ} (h : ℝ) (j : Fin d) : Frequency d :=
  fun k => if k = j then 2 * Real.pi / h else 0

theorem phase_period_shift {d : ℕ} (h : ℝ) (hh : 0 < h)
    (n : Lattice d) (y : Frequency d) (j : Fin d) :
    phase h n (y + periodShift h j) = phase h n y + (n j : ℝ) * (2 * Real.pi) := by
  classical
  unfold phase
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have H : (∑ k : Fin d, (n k : ℝ) * periodShift h j k) =
      (n j : ℝ) * (2 * Real.pi / h) := by
    rw [Finset.sum_eq_single j]
    · simp [periodShift]
    · intro k hk hne; simp [periodShift, hne]
    · simp
  rw [H]
  field_simp [hh.ne']

theorem fourierKernel_period_shift (x : ℝ) (m : ℤ) :
    fourierKernel (x + (m : ℝ) * (2 * Real.pi)) = fourierKernel x := by
  apply Complex.ext <;>
    simp [fourierKernel, Complex.exp_re, Complex.exp_im, Complex.mul_re,
      Complex.mul_im, Real.cos_neg, Real.sin_neg]
  · rw [← neg_add, add_comm ((m : ℝ) * (2 * Real.pi)) x,
      Real.cos_neg, Real.cos_add_int_mul_two_pi]
  · rw [← neg_add, add_comm ((m : ℝ) * (2 * Real.pi)) x,
      Real.sin_neg, Real.sin_add_int_mul_two_pi]

theorem fourier_periodic_coordinate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Seq d) (y : Frequency d) (j : Fin d) :
    fourier h f (y + periodShift h j) = fourier h f y := by
  unfold fourier
  congr 1
  apply tsum_congr
  intro n
  rw [phase_period_shift h hh, fourierKernel_period_shift]

end Hartley
