import Hartley.Extensions.BesselDiagonalV58
import Hartley.AbsoluteInversion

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
    apply Integrable.of_bound (by dsimp [F]; fun_prop) ‖c i‖
    exact Eventually.of_forall (fun y => by simp [F,norm_mul,fourierKernel_norm])
  have hs : Summable (fun i => ∫ y, ‖F i y‖ ∂freqMeasure d 1) := by
    convert hc using 1
    funext i
    simp [F,norm_mul,fourierKernel_norm,integral_const,Measure.real,freqMeasure_mass_one]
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
  apply product_norm_summable
  · simpa [norm_div,norm_pow,Complex.norm_natCast] using
      Real.summable_pow_div_factorial ‖z‖
  · simpa [norm_div,norm_pow,Complex.norm_natCast] using
      Real.summable_pow_div_factorial ‖w‖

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
  rw [E]

/-- Exact product of exponentials on the unit physical torus, before the
Bessel coefficient reindexing. -/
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
      simp [phase,Fin.sum_univ_one,Int.cast_sub]; ring
    rw [P,fourierKernel_add,hpow,hpow]
    simp only [a,b,mul_pow]
    ring
  rw [E,(product_norm_summable a b ha hb).of_norm.tsum_prod]
  simp_rw [tsum_mul_left,tsum_mul_right]
  have A : (∑' k, a k) = Complex.exp (z * fourierKernel (y 0)) := by
    first | exact Complex.exp_eq_tsum.symm | exact (Complex.exp_eq_tsum _).symm | exact?
  have B : (∑' k, b k) = Complex.exp (w * fourierKernel (-y 0)) := by
    first | exact Complex.exp_eq_tsum.symm | exact (Complex.exp_eq_tsum _).symm | exact?
  rw [A,B]

end Hartley
