import Hartley.HYTransfer
import Mathlib.Analysis.Complex.Hadamard

open scoped BigOperators
open Complex.HadamardThreeLines
namespace Hartley

/-! Finite weighted bilinear Riesz–Thorin on the (1,1) to (2,2)
segment. Endpoint bounds are premises of this general lemma, not assumed
Fourier inequalities. The strip family is an actual finite entire sum. -/
noncomputable def stripProfile (p : ℝ) (x z : ℂ) : ℂ :=
  if x = 0 then 0 else x / (‖x‖ : ℂ) *
    (‖x‖ : ℂ) ^ ((p : ℂ) * (1-z/2))

theorem stripProfile_differentiable_candidate (p : ℝ) (x : ℂ) :
    Differentiable ℂ (stripProfile p x) := by
  by_cases hx : x = 0
  · have E : stripProfile p x = (fun _ : ℂ => (0 : ℂ)) := by
      funext z
      simp [stripProfile, hx]
    rw [E]
    exact differentiable_const _
  · have hnorm : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
    have E : stripProfile p x = (fun z : ℂ => x / (‖x‖ : ℂ) *
        (‖x‖ : ℂ) ^ ((p : ℂ) * (1-z/2))) := by
      funext z
      exact if_neg hx
    rw [E]
    have H : Differentiable ℂ (fun z : ℂ =>
        (‖x‖ : ℂ) ^ ((p : ℂ) * (1-z/2))) := by
      apply Differentiable.const_cpow
      · fun_prop
      · first | exact Or.inl hnorm | exact fun _ => Or.inl hnorm
    exact H.const_mul _

theorem stripProfile_norm_candidate (p : ℝ) (x z : ℂ) (he : 0 < p*(1-z.re/2)) :
    ‖stripProfile p x z‖ = ‖x‖ ^ (p*(1-z.re/2)) := by
  by_cases hx : x = 0
  · simp [stripProfile,hx,Real.zero_rpow he.ne']
  · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [stripProfile,if_neg hx,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,
      div_self hn.ne',one_mul,Complex.norm_cpow_eq_rpow_re_of_pos hn]
    congr 1
    simp [Complex.mul_re]

theorem stripProfile_center_candidate (p θ : ℝ) (hθ : p*(1-θ/2)=1) (x : ℂ) :
    stripProfile p x (θ : ℂ) = x := by
  by_cases hx : x=0
  · simp [stripProfile,hx]
  · have E : (p : ℂ)*(1-(θ : ℂ)/2)=1 := by exact_mod_cast hθ
    rw [stripProfile,if_neg hx,E,Complex.cpow_one,div_mul_cancel₀]
    exact_mod_cast norm_ne_zero_iff.mpr hx

theorem stripProfile_left_candidate (p : ℝ) (hp : 0 < p) (x z : ℂ) (hz : z.re=0) :
    ‖stripProfile p x z‖ = ‖x‖ ^ p := by
  rw [stripProfile_norm_candidate p x z (by rw [hz]; linarith),hz]
  ring_nf

theorem stripProfile_right_candidate (p : ℝ) (hp : 0 < p) (x z : ℂ) (hz : z.re=1) :
    ‖stripProfile p x z‖ ^ 2 = ‖x‖ ^ p := by
  rw [stripProfile_norm_candidate p x z (by rw [hz]; linarith),← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg x),hz]
  congr 1; ring

/-- A coarse strip bound independent of the imaginary coordinate. -/
theorem stripProfile_bound_candidate (p : ℝ) (hp : 0 < p) (x z : ℂ)
    (hz : z ∈ verticalClosedStrip 0 1) : ‖stripProfile p x z‖ ≤ max 1 (‖x‖ ^ p) := by
  change 0 ≤ z.re ∧ z.re ≤ 1 at hz
  have he : 0 < p*(1-z.re/2) := mul_pos hp (by linarith)
  rw [stripProfile_norm_candidate p x z he]
  by_cases hx : ‖x‖ ≤ 1
  · exact (Real.rpow_le_one (norm_nonneg x) hx he.le).trans (le_max_left _ _)
  · have h1 : 1 ≤ ‖x‖ := le_of_not_ge hx
    exact (Real.rpow_le_rpow_of_exponent_le h1 (by nlinarith [mul_nonneg hp.le hz.1])).trans (le_max_right _ _)

noncomputable def bilinearForm {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℂ) (u : I → ℂ) (v : J → ℂ) : ℂ :=
  ∑ i, ∑ j, A i j * u i * v j

noncomputable def weightedPower {I : Type*} [Fintype I]
    (w : I → ℝ) (p : ℝ) (u : I → ℂ) : ℝ := ∑ i, w i * ‖u i‖ ^ p

/-- General normalized interpolation bound. This proves the middle estimate
from the two endpoint hypotheses using the pinned Mathlib strip theorem. -/
theorem finite_bilinear_interpolation_candidate {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℂ) (w : I → ℝ) (v : J → ℝ) (p θ M₀ M₁ : ℝ)
    (hp : 0 < p) (hθ : θ ∈ Set.Icc (0:ℝ) 1) (hcenter : p*(1-θ/2)=1)
    (left : ∀ x y, weightedPower w 1 x = 1 → weightedPower v 1 y = 1 →
      ‖bilinearForm A x y‖ ≤ M₀)
    (right : ∀ x y, weightedPower w 2 x = 1 → weightedPower v 2 y = 1 →
      ‖bilinearForm A x y‖ ≤ M₁)
    (x : I → ℂ) (y : J → ℂ) (hx : weightedPower w p x = 1)
    (hy : weightedPower v p y = 1) :
    ‖bilinearForm A x y‖ ≤ M₀ ^ (1-θ) * M₁ ^ θ := by
  let F : ℂ → ℂ := fun z => bilinearForm A (fun i => stripProfile p (x i) z) (fun j => stripProfile p (y j) z)
  have hdiff : Differentiable ℂ F := by
    let T : I → J → ℂ → ℂ := fun i j z =>
      A i j * stripProfile p (x i) z * stripProfile p (y j) z
    have hT (i : I) (j : J) : Differentiable ℂ (T i j) :=
      ((stripProfile_differentiable_candidate p (x i)).const_mul (A i j)).mul
        (stripProfile_differentiable_candidate p (y j))
    have hrow (i : I) : Differentiable ℂ (∑ j : J, T i j) := by
      apply Differentiable.sum
      intro j _
      exact hT i j
    have hsum : Differentiable ℂ (∑ i : I, ∑ j : J, T i j) := by
      apply Differentiable.sum
      intro i _
      exact hrow i
    have E : F = (∑ i : I, ∑ j : J, T i j) := by
      funext z
      simp only [F, bilinearForm, Finset.sum_apply, T]
    rw [E]
    exact hsum
  have hB : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1) := by
    refine ⟨∑ i, ∑ j, ‖A i j‖ * max 1 (‖x i‖^p) * max 1 (‖y j‖^p), ?_⟩
    rintro a ⟨z,hz,rfl⟩
    change ‖F z‖ ≤ _
    unfold F bilinearForm
    calc
      _ ≤ ∑ i, ‖∑ j, A i j * stripProfile p (x i) z * stripProfile p (y j) z‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j hj
        simp only [norm_mul]
        gcongr
        · exact stripProfile_bound_candidate p hp _ _ hz
        · exact stripProfile_bound_candidate p hp _ _ hz
  have hL : ∀ z ∈ Complex.re ⁻¹' ({0}:Set ℝ), ‖F z‖ ≤ M₀ := by
    intro z hz
    change z.re = 0 at hz
    apply left
    · simpa only [weightedPower,Real.rpow_one,stripProfile_left_candidate p hp _ z hz] using hx
    · simpa only [weightedPower,Real.rpow_one,stripProfile_left_candidate p hp _ z hz] using hy
  have hR : ∀ z ∈ Complex.re ⁻¹' ({1}:Set ℝ), ‖F z‖ ≤ M₁ := by
    intro z hz
    change z.re = 1 at hz
    apply right
    · simpa only [weightedPower,Real.rpow_two,stripProfile_right_candidate p hp _ z hz] using hx
    · simpa only [weightedPower,Real.rpow_two,stripProfile_right_candidate p hp _ z hz] using hy
  have hz : (θ:ℂ) ∈ verticalClosedStrip 0 1 := by simpa [verticalClosedStrip] using hθ
  have H := norm_le_interp_of_mem_verticalClosedStrip₀₁' F hz hdiff.diffContOnCl hB hL hR
  simpa only [F,Complex.ofReal_re,stripProfile_center_candidate p θ hcenter] using H

end Hartley
