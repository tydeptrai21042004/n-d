import Hartley.Extensions.BesselDiagonalV58
import Hartley.AbsoluteInversion
import Mathlib.Analysis.SpecialFunctions.Exponential

open MeasureTheory Filter
open scoped BigOperators ENNReal
namespace Hartley

/-- Extract a Fourier coefficient of an absolutely convergent sum of
characters. The indexing map need not be injective, so this explicitly
handles collisions of exponential powers on a diagonal. -/
theorem inverse_character_series_v63_candidate {I : Type*} [Countable I] {d : ℕ}
    (c : I → ℂ) (m : I → Lattice d) (hc : Summable (fun i => ‖c i‖)) (n : Lattice d) :
    inverseFourier 1 (fun y => ∑' i, c i * fourierKernel (phase 1 (m i) y)) n =
      ∑' i, if m i = n then c i else 0 := by
  classical
  letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  let F : I → Frequency d → ℂ := fun i y => c i *
    (fourierKernel (phase 1 (m i) y) * fourierKernel (-(phase 1 n y)))
  have hi (i : I) : Integrable (F i) (freqMeasure d 1) := by
    have hcont : Continuous (F i) :=
      continuous_const.mul ((fourierKernel_continuous.comp (phase_continuous 1 (m i))).mul
        (fourierKernel_continuous.comp (phase_continuous 1 n).neg))
    apply Integrable.of_bound hcont.aestronglyMeasurable ‖c i‖
    exact Eventually.of_forall (fun y => by simp [F,fourierKernel_norm])
  have hs : Summable (fun i => ∫ y, ‖F i y‖ ∂freqMeasure d 1) := by
    convert hc using 1
    funext i
    simp [F,fourierKernel_norm,integral_const,Measure.real,freqMeasure_mass_one]
  unfold inverseFourier
  have E : (fun y => (∑' i, c i * fourierKernel (phase 1 (m i) y)) * fourierKernel (-(phase 1 n y))) =
      fun y => ∑' i, F i y := by
    funext y
    rw [← tsum_mul_right]
    simp only [F,mul_assoc]
  rw [E,← integral_tsum_of_summable_integral_norm hi hs]
  apply tsum_congr
  intro i
  simp only [F,integral_const_mul,freq_character_pair_one,mul_ite,mul_one,mul_zero]

/-- The actual two-dimensional sum of exponential coefficients is absolutely
convergent for arbitrary real or complex exponential arguments. -/
theorem double_exponential_coefficients_summable_v63_candidate (z w : ℂ) :
    Summable (fun p : ℕ × ℕ => ‖(z^p.1/(Nat.factorial p.1:ℂ)) *
      (w^p.2/(Nat.factorial p.2:ℂ))‖) := by
  let a : ℕ → ℂ := fun k => z^k/(Nat.factorial k:ℂ)
  let b : ℕ → ℂ := fun k => w^k/(Nat.factorial k:ℂ)
  have ha : Summable (fun k => ‖a k‖) := by
    simpa only [a,norm_div,norm_pow,Complex.norm_natCast] using
      Real.summable_pow_div_factorial ‖z‖
  have hb : Summable (fun k => ‖b k‖) := by
    simpa only [b,norm_div,norm_pow,Complex.norm_natCast] using
      Real.summable_pow_div_factorial ‖w‖
  change Summable (fun p : ℕ × ℕ => ‖a p.1 * b p.2‖)
  exact product_norm_summable a b ha hb

noncomputable def exponentialCharacterSeriesV63 (z w : ℂ) (y : Frequency 1) : ℂ :=
  ∑' p : ℕ × ℕ, (z^p.1/(Nat.factorial p.1:ℂ)) * (w^p.2/(Nat.factorial p.2:ℂ)) *
      fourierKernel (phase 1 (fun _ => (p.1:ℤ)-(p.2:ℤ)) y)

/-- The Fourier integral of the exponential character series is exactly its
collision-filtered coefficient, with arbitrary integer order. -/
theorem exponential_character_integral_v63_candidate (z w : ℂ) (k : ℤ) :
    inverseFourier 1 (exponentialCharacterSeriesV63 z w) (fun _ => k) =
      ∑' p : ℕ × ℕ, if (p.1:ℤ)-(p.2:ℤ)=k then
        (z^p.1/(Nat.factorial p.1:ℂ))*(w^p.2/(Nat.factorial p.2:ℂ)) else 0 := by
  unfold exponentialCharacterSeriesV63
  rw [inverse_character_series_v63_candidate _ _ (double_exponential_coefficients_summable_v63_candidate z w)]
  apply tsum_congr
  intro p
  have E : (fun _ : Fin 1 => (p.1:ℤ)-(p.2:ℤ)) = (fun _ => k) ↔ (p.1:ℤ)-(p.2:ℤ)=k := by
    constructor
    · intro H; exact congrFun H 0
    · intro H; simp [H]
  by_cases H : (p.1:ℤ)-(p.2:ℤ)=k
  · simp only [if_pos H, if_pos (E.mpr H)]
  · simp only [if_neg H, if_neg (fun he => H (E.mp he))]

/-- Exact product of exponentials on the unit physical torus, before the
Bessel coefficient reindexing. -/
set_option maxHeartbeats 1000000 in
theorem exponential_character_product_v63_candidate (z w : ℂ) (y : Frequency 1) :
    exponentialCharacterSeriesV63 z w y =
      Complex.exp (z * fourierKernel (y 0)) * Complex.exp (w * fourierKernel (-y 0)) := by
  let a : ℕ → ℂ := fun k => (z * fourierKernel (y 0))^k/(Nat.factorial k:ℂ)
  let b : ℕ → ℂ := fun k => (w * fourierKernel (-y 0))^k/(Nat.factorial k:ℂ)
  have ha : Summable (fun k => ‖a k‖) := by
    simpa [a,norm_div,norm_pow,Complex.norm_natCast,norm_mul,fourierKernel_norm] using Real.summable_pow_div_factorial ‖z‖
  have hb : Summable (fun k => ‖b k‖) := by
    simpa [b,norm_div,norm_pow,Complex.norm_natCast,norm_mul,fourierKernel_norm] using Real.summable_pow_div_factorial ‖w‖
  have hpow (x : ℝ) (k : ℕ) : fourierKernel ((k:ℝ)*x) = fourierKernel x ^ k := by
    induction k with
    | zero => simp [fourierKernel]
    | succ k ih => rw [Nat.cast_succ,add_mul,one_mul,fourierKernel_add,ih,pow_succ]
  have E : exponentialCharacterSeriesV63 z w y = ∑' p : ℕ × ℕ, a p.1*b p.2 := by
    unfold exponentialCharacterSeriesV63
    apply tsum_congr
    intro p
    have P : phase 1 (fun _ : Fin 1 => (p.1:ℤ)-(p.2:ℤ)) y = (p.1:ℝ)*y 0+(p.2:ℝ)*(-y 0) := by
      simp [phase,Int.cast_sub]; ring
    rw [P,fourierKernel_add,hpow,hpow]
    simp only [a,b,mul_pow]
    ring
  have hs : Summable (fun p : ℕ × ℕ => a p.1 * b p.2) :=
    (product_norm_summable a b ha hb).of_norm
  have hexp (v : ℂ) : (∑' k : ℕ, v^k/(Nat.factorial k:ℂ)) = Complex.exp v := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  calc
    _ = ∑' p : ℕ × ℕ, a p.1 * b p.2 := E
    _ = ∑' j : ℕ, ∑' k : ℕ, a j * b k := hs.tsum_prod
    _ = (∑' j, a j) * (∑' k, b k) := by
      simp only [tsum_mul_left, tsum_mul_right]
    _ = _ := by
      rw [show (∑' j, a j) = Complex.exp (z * fourierKernel (y 0)) from hexp _,
        show (∑' k, b k) = Complex.exp (w * fourierKernel (-y 0)) from hexp _]

end Hartley
