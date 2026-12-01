import Hartley.CountingNorms

open scoped BigOperators ENNReal
open Filter MeasureTheory
namespace Hartley

/-- Unit modulus of the Fourier character. -/
theorem fourierKernel_norm (x : ℝ) : ‖fourierKernel x‖ = 1 := by
  unfold fourierKernel
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

/-- Absolute summability of Fourier series for arbitrary ℓ¹ coefficients. -/
theorem fourier_absolute {d : ℕ} (h : ℝ) (f : Seq d)
    (hf : Summable (fun n => ‖f n‖)) (y : Frequency d) :
    Summable (fun n => ‖f n * fourierKernel (phase h n y)‖) := by
  simpa only [norm_mul, fourierKernel_norm, mul_one] using hf

/-- Pointwise ℓ¹→L∞ Fourier bound in the original lattice normalization. -/
theorem fourier_l1_bound {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : Summable (fun n => ‖f n‖)) (y : Frequency d) :
    ‖fourier h f y‖ ≤ h ^ d * ∑' n, ‖f n‖ := by
  unfold fourier
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh.le d)
  calc
    ‖∑' n, f n * fourierKernel (phase h n y)‖ ≤
        ∑' n, ‖f n * fourierKernel (phase h n y)‖ :=
      norm_tsum_le_tsum_norm (fourier_absolute h f hf y)
    _ = ∑' n, ‖f n‖ := by simp only [norm_mul, fourierKernel_norm, mul_one]

/-- A uniform bound sufficient for summability and dominated series arguments. -/
theorem cas_abs_bound (x : ℝ) : |cas x| ≤ Real.sqrt 2 := by
  have hx := cas_sq_le_two x
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnon := Real.sqrt_nonneg 2
  rw [abs_le]
  constructor <;> nlinarith

/-- Hartley summands are absolutely summable on ℓ¹. -/
theorem joint_absolute {d : ℕ} (h : ℝ) (f : Seq d)
    (hf : Summable (fun n => ‖f n‖)) (y : Frequency d) :
    Summable (fun n => ‖f n * (cas (phase h n y) : ℂ)‖) := by
  have hmajor : Summable (fun n => ‖f n‖ * Real.sqrt 2) := hf.mul_right _
  refine hmajor.of_norm_bounded _ ?_
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (cas_abs_bound _) (norm_nonneg _)

/-- Infinite-series conversion, not restricted to finite-support inputs. -/
theorem joint_series_conversion {d : ℕ} (h : ℝ) (f : Seq d)
    (hf : Summable (fun n => ‖f n‖)) (y : Frequency d) :
    jointHartley h f y = a * fourier h f y + b * fourier h f (-y) := by
  have h1 : Summable (fun n => f n * fourierKernel (phase h n y)) :=
    (fourier_absolute h f hf y).of_norm
  have h2 : Summable (fun n => f n * fourierKernel (phase h n (-y))) :=
    (fourier_absolute h f hf (-y)).of_norm
  unfold jointHartley fourier
  have H : (fun n : Lattice d => f n * (cas (phase h n y) : ℂ)) =
      (fun n => a * (f n * fourierKernel (phase h n y)) +
        b * (f n * fourierKernel (phase h n (-y)))) := by
    funext n
    rw [cas_fourier_kernel, phase_neg_frequency]
    ring
  rw [H, (h1.mul_left a).tsum_add (h2.mul_left b), tsum_mul_left, tsum_mul_left]
  ring

/-- Reflection reindexing for the full character series. -/
theorem fourier_reflect {d : ℕ} (h : ℝ) (f : Seq d) (y : Frequency d) :
    fourier h (reflect f) y = fourier h f (-y) := by
  unfold fourier reflect
  congr 1
  let e : Lattice d ≃ Lattice d := Equiv.neg _
  calc
    (∑' n, f (-n) * fourierKernel (phase h n y)) =
      ∑' n, f (-(e n)) * fourierKernel (phase h (e n) y) :=
        (e.tsum_eq (fun n => f (-n) * fourierKernel (phase h n y))).symm
    _ = _ := by
      apply tsum_congr
      intro n
      change f (-(-n)) * fourierKernel (phase h (-n) y) = _
      rw [neg_neg, phase_neg_lattice, phase_neg_frequency]

/-- FΦ = H on the actual infinite-series domain. -/
theorem joint_operator_l1 {d : ℕ} (h : ℝ) (f : Seq d)
    (hf : Summable (fun n => ‖f n‖)) : jointHartley h f = fourier h (phi f) := by
  funext y
  rw [joint_series_conversion h f hf y, ← fourier_reflect h f y]
  have hr : Summable (fun n => ‖reflect f n‖) := by
    change Summable ((fun n => ‖f n‖) ∘ (Equiv.neg (Lattice d)))
    exact (Equiv.neg (Lattice d)).summable_iff.mpr hf
  have h1 := (fourier_absolute h f hf y).of_norm
  have h2 := (fourier_absolute h (reflect f) hr y).of_norm
  unfold fourier
  have H : (fun n => phi f n * fourierKernel (phase h n y)) =
      (fun n => a * (f n * fourierKernel (phase h n y)) +
        b * (reflect f n * fourierKernel (phase h n y))) := by
    funext n
    simp only [phi, mix, reflect]
    ring
  rw [H, (h1.mul_left a).tsum_add (h2.mul_left b), tsum_mul_left, tsum_mul_left]
  ring

end Hartley
