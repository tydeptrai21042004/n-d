import Hartley.Extensions.LaplacianSpectralV57
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open scoped BigOperators
open Set
namespace Hartley

/-- Integrate a nonnegative derivative from zero, without any small-argument
restriction. All derivatives here are classical real derivatives. -/
theorem nonneg_from_derivative_v69_candidate (f g : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (g x) x) (hzero : 0 ≤ f 0)
    (hg : ∀ x ≥ 0, 0 ≤ g x) : ∀ x ≥ 0, 0 ≤ f x := by
  have H : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)).continuousOn
    · intro x hx; exact (hf x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hf x).deriv]
      exact hg x (le_of_lt (by simpa [interior_Ici] using hx))
  intro x hx
  exact hzero.trans (H (by simp) hx hx)

/-- The upper sixth-order cosine bound, proved by six monotonicity steps. -/
theorem cos_upper_six_v69_candidate : ∀ x : ℝ, 0 ≤ x → 0 ≤ (((1:ℝ)/1) * (1:ℝ) + ((-1:ℝ)/2) * x^2 + ((1:ℝ)/24) * x^4 + ((1:ℝ)/720) * x^6 + (-1:ℝ) * Real.cos x) := by
  have H6 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (((1:ℝ)/1) * (1:ℝ) + (1:ℝ) * Real.cos x) := by
    intro x hx
    nlinarith [Real.cos_le_one x, Real.neg_one_le_cos x]
  have H5 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (((1:ℝ)/1) * x^1 + (1:ℝ) * Real.sin x) := by
    apply nonneg_from_derivative_v69_candidate (fun x => ((1:ℝ)/1) * x^1 + (1:ℝ) * Real.sin x) (fun x => ((1:ℝ)/1) * (1:ℝ) + (1:ℝ) * Real.cos x)
    · intro x
      convert ((((hasDerivAt_id x).pow 1).const_mul ((1:ℝ)/1))).add ((Real.hasDerivAt_sin x).const_mul (1:ℝ)) using 1 <;> ring
    · norm_num
    · exact H6
  have H4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (((1:ℝ)/1) * (1:ℝ) + ((1:ℝ)/2) * x^2 + (-1:ℝ) * Real.cos x) := by
    apply nonneg_from_derivative_v69_candidate (fun x => ((1:ℝ)/1) * (1:ℝ) + ((1:ℝ)/2) * x^2 + (-1:ℝ) * Real.cos x) (fun x => ((1:ℝ)/1) * x^1 + (1:ℝ) * Real.sin x)
    · intro x
      convert (((hasDerivAt_const x ((1:ℝ)/1 * 1))).add (((hasDerivAt_id x).pow 2).const_mul ((1:ℝ)/2))).add ((Real.hasDerivAt_cos x).const_mul (-1:ℝ)) using 1 <;> (try dsimp only [id]) <;> ring
    · norm_num
    · exact H5
  have H3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (((1:ℝ)/1) * x^1 + ((1:ℝ)/6) * x^3 + (-1:ℝ) * Real.sin x) := by
    apply nonneg_from_derivative_v69_candidate (fun x => ((1:ℝ)/1) * x^1 + ((1:ℝ)/6) * x^3 + (-1:ℝ) * Real.sin x) (fun x => ((1:ℝ)/1) * (1:ℝ) + ((1:ℝ)/2) * x^2 + (-1:ℝ) * Real.cos x)
    · intro x
      convert (((((hasDerivAt_id x).pow 1).const_mul ((1:ℝ)/1))).add (((hasDerivAt_id x).pow 3).const_mul ((1:ℝ)/6))).add ((Real.hasDerivAt_sin x).const_mul (-1:ℝ)) using 1 <;> (try dsimp only [id]) <;> ring
    · norm_num
    · exact H4
  have H2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (((-1:ℝ)/1) * (1:ℝ) + ((1:ℝ)/2) * x^2 + ((1:ℝ)/24) * x^4 + (1:ℝ) * Real.cos x) := by
    apply nonneg_from_derivative_v69_candidate (fun x => ((-1:ℝ)/1) * (1:ℝ) + ((1:ℝ)/2) * x^2 + ((1:ℝ)/24) * x^4 + (1:ℝ) * Real.cos x) (fun x => ((1:ℝ)/1) * x^1 + ((1:ℝ)/6) * x^3 + (-1:ℝ) * Real.sin x)
    · intro x
      convert ((((hasDerivAt_const x ((-1:ℝ)/1 * 1))).add (((hasDerivAt_id x).pow 2).const_mul ((1:ℝ)/2))).add (((hasDerivAt_id x).pow 4).const_mul ((1:ℝ)/24))).add ((Real.hasDerivAt_cos x).const_mul (1:ℝ)) using 1 <;> (try dsimp only [id]) <;> ring
    · norm_num
    · exact H3
  have H1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (((-1:ℝ)/1) * x^1 + ((1:ℝ)/6) * x^3 + ((1:ℝ)/120) * x^5 + (1:ℝ) * Real.sin x) := by
    apply nonneg_from_derivative_v69_candidate (fun x => ((-1:ℝ)/1) * x^1 + ((1:ℝ)/6) * x^3 + ((1:ℝ)/120) * x^5 + (1:ℝ) * Real.sin x) (fun x => ((-1:ℝ)/1) * (1:ℝ) + ((1:ℝ)/2) * x^2 + ((1:ℝ)/24) * x^4 + (1:ℝ) * Real.cos x)
    · intro x
      convert ((((((hasDerivAt_id x).pow 1).const_mul ((-1:ℝ)/1))).add (((hasDerivAt_id x).pow 3).const_mul ((1:ℝ)/6))).add (((hasDerivAt_id x).pow 5).const_mul ((1:ℝ)/120))).add ((Real.hasDerivAt_sin x).const_mul (1:ℝ)) using 1 <;> (try dsimp only [id]) <;> ring
    · norm_num
    · exact H2
  have H0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (((1:ℝ)/1) * (1:ℝ) + ((-1:ℝ)/2) * x^2 + ((1:ℝ)/24) * x^4 + ((1:ℝ)/720) * x^6 + (-1:ℝ) * Real.cos x) := by
    apply nonneg_from_derivative_v69_candidate (fun x => ((1:ℝ)/1) * (1:ℝ) + ((-1:ℝ)/2) * x^2 + ((1:ℝ)/24) * x^4 + ((1:ℝ)/720) * x^6 + (-1:ℝ) * Real.cos x) (fun x => ((-1:ℝ)/1) * x^1 + ((1:ℝ)/6) * x^3 + ((1:ℝ)/120) * x^5 + (1:ℝ) * Real.sin x)
    · intro x
      convert (((((hasDerivAt_const x ((1:ℝ)/1 * 1))).add (((hasDerivAt_id x).pow 2).const_mul ((-1:ℝ)/2))).add (((hasDerivAt_id x).pow 4).const_mul ((1:ℝ)/24))).add (((hasDerivAt_id x).pow 6).const_mul ((1:ℝ)/720))).add ((Real.hasDerivAt_cos x).const_mul (-1:ℝ)) using 1 <;> (try dsimp only [id]) <;> ring
    · norm_num
    · exact H1
  exact H0

/-- The lower sixth-order cosine bound, proved by six monotonicity steps. -/
theorem cos_lower_six_v69_candidate : ∀ x : ℝ, 0 ≤ x → 0 ≤ (((-1:ℝ)/1) * (1:ℝ) + ((1:ℝ)/2) * x^2 + ((-1:ℝ)/24) * x^4 + ((1:ℝ)/720) * x^6 + (1:ℝ) * Real.cos x) := by
  have H6 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (((1:ℝ)/1) * (1:ℝ) + (-1:ℝ) * Real.cos x) := by
    intro x hx
    nlinarith [Real.cos_le_one x, Real.neg_one_le_cos x]
  have H5 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (((1:ℝ)/1) * x^1 + (-1:ℝ) * Real.sin x) := by
    apply nonneg_from_derivative_v69_candidate (fun x => ((1:ℝ)/1) * x^1 + (-1:ℝ) * Real.sin x) (fun x => ((1:ℝ)/1) * (1:ℝ) + (-1:ℝ) * Real.cos x)
    · intro x
      convert ((((hasDerivAt_id x).pow 1).const_mul ((1:ℝ)/1))).add ((Real.hasDerivAt_sin x).const_mul (-1:ℝ)) using 1 <;> ring
    · norm_num
    · exact H6
  have H4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (((-1:ℝ)/1) * (1:ℝ) + ((1:ℝ)/2) * x^2 + (1:ℝ) * Real.cos x) := by
    apply nonneg_from_derivative_v69_candidate (fun x => ((-1:ℝ)/1) * (1:ℝ) + ((1:ℝ)/2) * x^2 + (1:ℝ) * Real.cos x) (fun x => ((1:ℝ)/1) * x^1 + (-1:ℝ) * Real.sin x)
    · intro x
      convert (((hasDerivAt_const x ((-1:ℝ)/1 * 1))).add (((hasDerivAt_id x).pow 2).const_mul ((1:ℝ)/2))).add ((Real.hasDerivAt_cos x).const_mul (1:ℝ)) using 1 <;> (try dsimp only [id]) <;> ring
    · norm_num
    · exact H5
  have H3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (((-1:ℝ)/1) * x^1 + ((1:ℝ)/6) * x^3 + (1:ℝ) * Real.sin x) := by
    apply nonneg_from_derivative_v69_candidate (fun x => ((-1:ℝ)/1) * x^1 + ((1:ℝ)/6) * x^3 + (1:ℝ) * Real.sin x) (fun x => ((-1:ℝ)/1) * (1:ℝ) + ((1:ℝ)/2) * x^2 + (1:ℝ) * Real.cos x)
    · intro x
      convert (((((hasDerivAt_id x).pow 1).const_mul ((-1:ℝ)/1))).add (((hasDerivAt_id x).pow 3).const_mul ((1:ℝ)/6))).add ((Real.hasDerivAt_sin x).const_mul (1:ℝ)) using 1 <;> (try dsimp only [id]) <;> ring
    · norm_num
    · exact H4
  have H2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (((1:ℝ)/1) * (1:ℝ) + ((-1:ℝ)/2) * x^2 + ((1:ℝ)/24) * x^4 + (-1:ℝ) * Real.cos x) := by
    apply nonneg_from_derivative_v69_candidate (fun x => ((1:ℝ)/1) * (1:ℝ) + ((-1:ℝ)/2) * x^2 + ((1:ℝ)/24) * x^4 + (-1:ℝ) * Real.cos x) (fun x => ((-1:ℝ)/1) * x^1 + ((1:ℝ)/6) * x^3 + (1:ℝ) * Real.sin x)
    · intro x
      convert ((((hasDerivAt_const x ((1:ℝ)/1 * 1))).add (((hasDerivAt_id x).pow 2).const_mul ((-1:ℝ)/2))).add (((hasDerivAt_id x).pow 4).const_mul ((1:ℝ)/24))).add ((Real.hasDerivAt_cos x).const_mul (-1:ℝ)) using 1 <;> (try dsimp only [id]) <;> ring
    · norm_num
    · exact H3
  have H1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (((1:ℝ)/1) * x^1 + ((-1:ℝ)/6) * x^3 + ((1:ℝ)/120) * x^5 + (-1:ℝ) * Real.sin x) := by
    apply nonneg_from_derivative_v69_candidate (fun x => ((1:ℝ)/1) * x^1 + ((-1:ℝ)/6) * x^3 + ((1:ℝ)/120) * x^5 + (-1:ℝ) * Real.sin x) (fun x => ((1:ℝ)/1) * (1:ℝ) + ((-1:ℝ)/2) * x^2 + ((1:ℝ)/24) * x^4 + (-1:ℝ) * Real.cos x)
    · intro x
      convert ((((((hasDerivAt_id x).pow 1).const_mul ((1:ℝ)/1))).add (((hasDerivAt_id x).pow 3).const_mul ((-1:ℝ)/6))).add (((hasDerivAt_id x).pow 5).const_mul ((1:ℝ)/120))).add ((Real.hasDerivAt_sin x).const_mul (-1:ℝ)) using 1 <;> (try dsimp only [id]) <;> ring
    · norm_num
    · exact H2
  have H0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (((-1:ℝ)/1) * (1:ℝ) + ((1:ℝ)/2) * x^2 + ((-1:ℝ)/24) * x^4 + ((1:ℝ)/720) * x^6 + (1:ℝ) * Real.cos x) := by
    apply nonneg_from_derivative_v69_candidate (fun x => ((-1:ℝ)/1) * (1:ℝ) + ((1:ℝ)/2) * x^2 + ((-1:ℝ)/24) * x^4 + ((1:ℝ)/720) * x^6 + (1:ℝ) * Real.cos x) (fun x => ((1:ℝ)/1) * x^1 + ((-1:ℝ)/6) * x^3 + ((1:ℝ)/120) * x^5 + (-1:ℝ) * Real.sin x)
    · intro x
      convert (((((hasDerivAt_const x ((-1:ℝ)/1 * 1))).add (((hasDerivAt_id x).pow 2).const_mul ((1:ℝ)/2))).add (((hasDerivAt_id x).pow 4).const_mul ((-1:ℝ)/24))).add (((hasDerivAt_id x).pow 6).const_mul ((1:ℝ)/720))).add ((Real.hasDerivAt_cos x).const_mul (1:ℝ)) using 1 <;> (try dsimp only [id]) <;> ring
    · norm_num
    · exact H1
  exact H0

/-- Global order-six Taylor remainder of the cosine. -/
theorem cos_taylor_six_v69_candidate (x : ℝ) :
    |Real.cos x - (1-x^2/2+x^4/24)| ≤ x^6/720 := by
  have H := cos_upper_six_v69_candidate |x| (abs_nonneg x)
  have J := cos_lower_six_v69_candidate |x| (abs_nonneg x)
  rw [Real.cos_abs, show |x|^2 = x^2 by exact sq_abs x,
    show |x|^4 = x^4 by calc
      |x|^4 = (|x|^2)^2 := by ring
      _ = x^4 := by rw [sq_abs]; ring,
    show |x|^6 = x^6 by calc
      |x|^6 = (|x|^2)^3 := by ring
      _ = x^6 := by rw [sq_abs]; ring] at H J
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The exact printed scalar stencil estimate, for every real frequency. -/
theorem stencil_taylor_v69_candidate (h y : ℝ) (hh : 0 < h) :
    |4/h^2 * Real.sin (h*y/2)^2 - y^2 + h^2*y^4/12| ≤ h^4*y^6/360 := by
  have C := Real.cos_two_mul (h*y/2)
  rw [show 2*(h*y/2)=h*y by ring] at C
  have E : 4/h^2 * Real.sin (h*y/2)^2 - y^2 + h^2*y^4/12 =
      -(2/h^2)*(Real.cos (h*y)-(1-(h*y)^2/2+(h*y)^4/24)) := by
    have C' : Real.cos (h*y) = 1-2*Real.sin (h*y/2)^2 := by
      nlinarith [Real.sin_sq_add_cos_sq (h*y/2)]
    rw [C']; field_simp [hh.ne']; ring
  rw [E,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2/h^2)]
  calc
    _ ≤ 2/h^2*((h*y)^6/720) := mul_le_mul_of_nonneg_left (cos_taylor_six_v69_candidate _) (by positivity)
    _ = _ := by field_simp [hh.ne']; ring

/-- The complete multidimensional remainder, including the second bound by
 the Euclidean sixth power. Written as the unique explicit residual. -/
theorem laplacian_taylor_v69_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (y : Frequency d) :
    let r := omega h y - (∑ j, (y j)^2) + h^2/12*(∑ j, (y j)^4)
    |r| ≤ h^4/360*(∑ j, (y j)^6) ∧
    h^4/360*(∑ j, (y j)^6) ≤ h^4/360*(∑ j, (y j)^2)^3 := by
  dsimp only
  constructor
  · have E : omega h y - (∑ j, (y j)^2) + h^2/12*(∑ j, (y j)^4) =
        ∑ j, (4/h^2*Real.sin (h*y j/2)^2-(y j)^2+h^2*(y j)^4/12) := by
      unfold omega
      simp only [Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl; intro j hj; ring
    rw [E]
    calc
      _ ≤ ∑ j, |4/h^2*Real.sin (h*y j/2)^2-(y j)^2+h^2*(y j)^4/12| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, h^4*(y j)^6/360 := Finset.sum_le_sum (fun j _ => stencil_taylor_v69_candidate h (y j) hh)
      _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj; ring
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    let S : ℝ := ∑ j, (y j)^2
    have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    calc
      _ ≤ ∑ j, (y j)^2*S^2 := by
        apply Finset.sum_le_sum
        intro j hj
        have H : (y j)^2 ≤ S := Finset.single_le_sum (fun k _ => sq_nonneg _) hj
        have J : ((y j)^2)^2 ≤ S^2 := pow_le_pow_left₀ (sq_nonneg _) H 2
        calc
          (y j)^6 = (y j)^2*((y j)^2)^2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left J (sq_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; change S*S^2=S^3; ring

end Hartley
