import Hartley.Extensions.SharpDualityV56

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-- The pointwise Hartley kernel loses its endpoint maximum at a phase
where cosine and sine are different. This includes the origin. -/
theorem cas_strict_v58_candidate (x : ℝ) (hx : Real.cos x ≠ Real.sin x) :
    |cas x| < Real.sqrt 2 := by
  have hs : 0 < (Real.cos x-Real.sin x)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
  have he : (cas x)^2 + (Real.cos x-Real.sin x)^2 = 2 := by
    unfold cas
    nlinarith [Real.sin_sq_add_cos_sq x]
  have ha := abs_nonneg (cas x)
  have hb := Real.sqrt_nonneg 2
  have H : |cas x|^2 < (Real.sqrt 2)^2 := by
    rw [sq_abs,Real.sq_sqrt (by norm_num)]; linarith
  nlinarith

/-- Actual finite Hartley transform: a single nonzero coefficient whose
kernel is not maximal forces strictness of the l1-to-L∞ pointwise bound.
This is the key pointwise step in the manuscript nonattainment argument. -/
theorem joint_finite_strict_v58_candidate {d : ℕ} (f : FinSeq d) (y : Frequency d)
    (n : Lattice d) (hn : n ∈ f.support)
    (hp : Real.cos (phase 1 n y) ≠ Real.sin (phase 1 n y)) :
    ‖jointHartley 1 f y‖ < Real.sqrt 2 * ∑ m ∈ f.support, ‖f m‖ := by
  rw [joint_finsupp_partial]
  simp only [jointPartial,Complex.ofReal_one,one_pow,one_mul]
  apply (norm_sum_le _ _).trans_lt
  rw [Finset.mul_sum]
  apply Finset.sum_lt_sum
  · intro m hm
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm (Real.sqrt 2)]
    exact mul_le_mul_of_nonneg_left (cas_abs_bound _) (norm_nonneg _)
  · refine ⟨n,hn,?_⟩
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm (Real.sqrt 2)]
    exact mul_lt_mul_of_pos_left (cas_strict_v58_candidate _ hp)
      (norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hn))

/-- Converse implication at a saturated Hartley value, stated directly on
finite sequences and the manuscript's actual phases. -/
theorem joint_finite_saturation_v58_candidate {d : ℕ} (f : FinSeq d) (y : Frequency d)
    (H : ‖jointHartley 1 f y‖ = Real.sqrt 2 * ∑ m ∈ f.support, ‖f m‖) :
    ∀ n ∈ f.support, Real.cos (phase 1 n y) = Real.sin (phase 1 n y) := by
  intro n hn
  by_contra hp
  have J := joint_finite_strict_v58_candidate f y n hn hp
  rw [H] at J
  exact (lt_irrefl _) J

/-- In particular, a finite sequence with nonzero origin coefficient never
saturates the Hartley l1-to-L∞ endpoint at any frequency. -/
theorem joint_origin_strict_v58_candidate {d : ℕ} (f : FinSeq d) (hf : f 0 ≠ 0) (y : Frequency d) :
    ‖jointHartley 1 f y‖ < Real.sqrt 2 * ∑ m ∈ f.support, ‖f m‖ := by
  apply joint_finite_strict_v58_candidate f y 0 (Finsupp.mem_support_iff.mpr hf)
  simp [phase]

/-- A strict two-term triangle inequality from a strict real inner-product
inequality. This is reusable for the Fourier common-phase equality case. -/
theorem complex_triangle_strict_v58_candidate (u v : ℂ)
    (h : u.re*v.re+u.im*v.im < ‖u‖*‖v‖) : ‖u+v‖ < ‖u‖+‖v‖ := by
  have E : ‖u+v‖^2 = ‖u‖^2+‖v‖^2+2*(u.re*v.re+u.im*v.im) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im]
    ring
  have H : ‖u+v‖^2 < (‖u‖+‖v‖)^2 := by linarith [E]
  nlinarith [norm_nonneg u,norm_nonneg v,norm_nonneg (u+v)]

/-- Two distinct phases with the same unit modulus have strictly smaller
sum modulus unless the phases agree. No Fourier equality is assumed. -/
theorem unit_complex_sum_strict_v58_candidate (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : u ≠ v) : ‖u+v‖ < 2 := by
  have hD : 0 < ‖u-v‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have E : ‖u-v‖^2 = ‖u‖^2+‖v‖^2-2*(u.re*v.re+u.im*v.im) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    ring
  have hdot : u.re*v.re+u.im*v.im < ‖u‖*‖v‖ := by rw [hu,hv] at E ⊢; nlinarith
  have H := complex_triangle_strict_v58_candidate u v hdot
  rw [hu,hv] at H
  norm_num at H
  exact H

end Hartley
