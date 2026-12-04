import Hartley.CharacterAlgebra

open MeasureTheory
open scoped BigOperators ENNReal
namespace Hartley

noncomputable def twoPointFrequency : Fin 4 → ℤ := ![1, -1, -3, 3]
noncomputable def twoPointCoefficient (s : ℝ) : Fin 4 → ℂ := ![a, b, -(s : ℂ)*a, -(s : ℂ)*b]

/-- Exact Fourier expansion of the manuscript's witness δ₁ - s δ₋₃ at h=1. -/
theorem twoPoint_expansion (s t : ℝ) :
    ((cas t - s*cas (-3*t) : ℝ) : ℂ) =
      ∑ i : Fin 4, twoPointCoefficient s i * fourierKernel ((twoPointFrequency i : ℝ)*t) := by
  push_cast
  rw [cas_fourier_kernel, cas_fourier_kernel]
  simp [Fin.sum_univ_succ, twoPointCoefficient, twoPointFrequency]
  ring_nf

set_option maxHeartbeats 8000000 in
/-- The exact coefficient at frequency zero after taking the fourth power.
The arithmetic is over ℂ with exact real symbolic s, not a sampled integral. -/
theorem twoPoint_zero_fourth (s : ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      if twoPointFrequency i + twoPointFrequency j + twoPointFrequency k + twoPointFrequency l = 0
      then twoPointCoefficient s i * twoPointCoefficient s j * twoPointCoefficient s k * twoPointCoefficient s l
      else 0) = ((3/2 + 2*s + 6*s^2 + (3/2)*s^4 : ℝ) : ℂ) := by
  -- Count the 44 zero-frequency ordered quadruples before expanding complex coefficients.
  have sum4 (g : Fin 4 → ℂ) : (∑ i, g i) = g 0 + (g 1 + (g 2 + g 3)) := by
    simp [Fin.sum_univ_succ]
  have k0 : twoPointFrequency 0 = 1 := rfl
  have k1 : twoPointFrequency 1 = -1 := rfl
  have k2 : twoPointFrequency 2 = -3 := rfl
  have k3 : twoPointFrequency 3 = 3 := rfl
  have count (c : Fin 4 → ℂ) :
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        if twoPointFrequency i + twoPointFrequency j + twoPointFrequency k + twoPointFrequency l = 0
        then c i * c j * c k * c l else 0) =
      6 * (c 0)^2 * (c 1)^2 + 4 * (c 0)^3 * c 2 +
        4 * (c 1)^3 * c 3 + 24 * c 0 * c 1 * c 2 * c 3 + 6 * (c 2)^2 * (c 3)^2 := by
    simp only [sum4, k0, k1, k2, k3]
    norm_num
    ring
  rw [count]
  have c0 : twoPointCoefficient s 0 = a := rfl
  have c1 : twoPointCoefficient s 1 = b := rfl
  have c2 : twoPointCoefficient s 2 = -(s : ℂ) * a := rfl
  have c3 : twoPointCoefficient s 3 = -(s : ℂ) * b := rfl
  rw [c0, c1, c2, c3]
  apply Complex.ext
  all_goals norm_num [a, b, pow_succ, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]
  all_goals ring

/-- General integration rule for four character sums, with exact moments on
[-π,π]. This is the finite algebra needed to identify the fourth-power integral. -/
theorem circle_four_character_integral (i j k l : ℤ) (c : ℂ) :
    (∫ t, c * fourierKernel ((i : ℝ)*t) * fourierKernel ((j : ℝ)*t) *
      fourierKernel ((k : ℝ)*t) * fourierKernel ((l : ℝ)*t) ∂circleInterval) =
      if i+j+k+l = 0 then c else 0 := by
  have H : (fun t : ℝ => c * fourierKernel ((i : ℝ)*t) * fourierKernel ((j : ℝ)*t) *
      fourierKernel ((k : ℝ)*t) * fourierKernel ((l : ℝ)*t)) =
      fun t => c * fourierKernel (((i+j+k+l : ℤ) : ℝ)*t) := by
    funext t
    simp only [mul_assoc, ← fourierKernel_add, Int.cast_add]
    congr 2
    ring
  rw [H, integral_const_mul, circle_integral_character]
  split_ifs <;> simp

set_option maxHeartbeats 2000000 in
/-- Candidate for the actual fourth moment of the manuscript's two-point
witness. All sums are finite, and character integration uses the real box. -/
theorem twoPoint_fourth_integral (s : ℝ) :
    (∫ t, (((cas t - s*cas (-3*t))^4 : ℝ) : ℂ) ∂circleInterval) =
      ((3/2 + 2*s + 6*s^2 + (3/2)*s^4 : ℝ) : ℂ) := by
  let C := twoPointCoefficient s
  let K := twoPointFrequency
  let T : Fin 4 → ℝ → ℂ := fun i t => C i * fourierKernel ((K i : ℝ)*t)
  let Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ → ℂ := fun i j k l t => T i t*T j t*T k t*T l t
  have E : (fun t : ℝ => (((cas t-s*cas (-3*t))^4 : ℝ) : ℂ)) =
      fun t => ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, Q i j k l t := by
    funext t
    rw [Complex.ofReal_pow, twoPoint_expansion, pow_succ, pow_succ, pow_succ, pow_one]
    simp only [T, Q, C, K, Finset.sum_mul, Finset.mul_sum]
    -- Expansion orders the factors oppositely to the chosen indexing.
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  letI : IsFiniteMeasure circleInterval := ⟨by rw [circleInterval_mass]; exact ENNReal.one_lt_top⟩
  have hi (i j k l : Fin 4) : Integrable (Q i j k l) circleInterval := by
    have hT (r : Fin 4) : Continuous (T r) := by
      exact continuous_const.mul (fourierKernel_continuous.comp (continuous_const.mul continuous_id))
    have hQ : Continuous (Q i j k l) := (((hT i).mul (hT j)).mul (hT k)).mul (hT l)
    apply Integrable.of_bound hQ.aestronglyMeasurable (‖C i‖*‖C j‖*‖C k‖*‖C l‖)
    apply Filter.Eventually.of_forall
    intro t
    simp [Q,T,fourierKernel_norm]
  have hij (i j k : Fin 4) : Integrable (fun t => ∑ l : Fin 4, Q i j k l t) circleInterval :=
    integrable_finset_sum _ (fun l _ => hi i j k l)
  have hi' (i j : Fin 4) : Integrable (fun t => ∑ k : Fin 4, ∑ l : Fin 4, Q i j k l t) circleInterval :=
    integrable_finset_sum _ (fun k _ => hij i j k)
  have hI (i : Fin 4) : Integrable (fun t => ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, Q i j k l t) circleInterval :=
    integrable_finset_sum _ (fun j _ => hi' i j)
  have H₁ :
      (∫ t, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, Q i j k l t ∂circleInterval) =
      ∑ i : Fin 4, ∫ t, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, Q i j k l t ∂circleInterval := by
    exact integral_finset_sum (s := Finset.univ)
      (f := fun i t => ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, Q i j k l t)
      (fun i _ => hI i)
  have H₂ (i : Fin 4) :
      (∫ t, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, Q i j k l t ∂circleInterval) =
      ∑ j : Fin 4, ∫ t, ∑ k : Fin 4, ∑ l : Fin 4, Q i j k l t ∂circleInterval := by
    exact integral_finset_sum (s := Finset.univ)
      (f := fun j t => ∑ k : Fin 4, ∑ l : Fin 4, Q i j k l t) (fun j _ => hi' i j)
  have H₃ (i j : Fin 4) :
      (∫ t, ∑ k : Fin 4, ∑ l : Fin 4, Q i j k l t ∂circleInterval) =
      ∑ k : Fin 4, ∫ t, ∑ l : Fin 4, Q i j k l t ∂circleInterval := by
    exact integral_finset_sum (s := Finset.univ)
      (f := fun k t => ∑ l : Fin 4, Q i j k l t) (fun k _ => hij i j k)
  have H₄ (i j k : Fin 4) :
      (∫ t, ∑ l : Fin 4, Q i j k l t ∂circleInterval) =
      ∑ l : Fin 4, ∫ t, Q i j k l t ∂circleInterval := by
    exact integral_finset_sum (s := Finset.univ)
      (f := fun l t => Q i j k l t) (fun l _ => hi i j k l)
  rw [E, H₁]
  simp_rw [H₂, H₃, H₄]
  have H (i j k l : Fin 4) : (∫ t, Q i j k l t ∂circleInterval) =
      if K i+K j+K k+K l = 0 then C i*C j*C k*C l else 0 := by
    have H' : Q i j k l = fun t => (C i*C j*C k*C l) * fourierKernel ((K i : ℝ)*t) *
      fourierKernel ((K j : ℝ)*t) * fourierKernel ((K k : ℝ)*t) * fourierKernel ((K l : ℝ)*t) := by
      funext t
      unfold Q T
      ring
    rw [H', circle_four_character_integral]
  simp_rw [H]
  exact twoPoint_zero_fourth s

end Hartley
