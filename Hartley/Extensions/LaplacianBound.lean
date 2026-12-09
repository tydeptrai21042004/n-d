import Hartley.Extensions.PDEScalar
import Hartley.Extensions.SeparableUpper

open MeasureTheory
open scoped BigOperators ENNReal
namespace Hartley

/-- Translation invariance on every positive exponent, including infinity. -/
theorem lattice_shift_norm_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞)
    (hp : p ≠ 0) (v : Lattice d) (f : Seq d) :
    seqNorm h p (fun n => f (n+v)) = seqNorm h p f := by
  let e : Lattice d ≃ Lattice d := {
    toFun := fun n => n+v
    invFun := fun n => n-v
    left_inv := by
      intro n
      change (n + v) - v = n
      simp
    right_inv := by
      intro n
      change (n - v) + v = n
      simp }
  rw [seqNorm_weight h hh p,seqNorm_weight h hh p,seqNorm_one_count,seqNorm_one_count]
  congr 1
  exact count_norm_equiv f e p hp

theorem seqNorm_finset_sum_bound_candidate {d : ℕ} {J : Type*} (h : ℝ) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (s : Finset J) (u : J → Seq d) :
    seqNorm h p (∑ j ∈ s, u j) ≤ ∑ j ∈ s, seqNorm h p (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [seqNorm]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (seqNorm_add_bound h p hp _ _).trans (add_le_add_left ih _)

/-- Full weighted lp estimate for the original finite-difference operator. -/
theorem laplacian_lp_bound_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (f : Seq d) :
    seqNorm h p (laplacian h f) ≤ ENNReal.ofReal (4*(d:ℝ)/h^2) * seqNorm h p f := by
  let u : Fin d → Seq d := fun j => (fun n => f (n+basisVec j)) +
    (fun n => f (n+(-basisVec j))) + (fun n => (-2:ℂ)*f n)
  let M := seqNorm h p f
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have H (j : Fin d) : seqNorm h p (u j) ≤ 4*M := by
    unfold u
    apply (seqNorm_add_bound h p hp _ _).trans
    apply (add_le_add (seqNorm_add_bound h p hp _ _) le_rfl).trans
    rw [lattice_shift_norm_candidate h hh p hp0,lattice_shift_norm_candidate h hh p hp0,seqNorm_scalar]
    have E : ‖(-2:ℂ)‖ₑ = (2:ℝ≥0∞) := by norm_num [← ofReal_norm_eq_enorm]
    rw [E]
    change M+M+2*M ≤ 4*M
    rw [show (4:ℝ≥0∞)=1+1+2 by norm_num]
    simp only [add_mul,one_mul,le_refl]
  have E : laplacian h f = fun n => ((h:ℂ)⁻¹^2)*(∑ j, u j) n := by
    funext n
    simp only [laplacian,Finset.sum_apply,u,Pi.add_apply,sub_eq_add_neg]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj; ring
  rw [E,seqNorm_scalar]
  have A : ‖((h:ℂ)⁻¹^2)‖ₑ = ENNReal.ofReal (h⁻¹^2) := by
    rw [← ofReal_norm_eq_enorm,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  rw [A]
  calc
    _ ≤ ENNReal.ofReal (h⁻¹^2) * (∑ j : Fin d, seqNorm h p (u j)) :=
      mul_le_mul_left' (seqNorm_finset_sum_bound_candidate h p hp Finset.univ u) _
    _ ≤ ENNReal.ofReal (h⁻¹^2) * (∑ _j : Fin d, 4*M) :=
      mul_le_mul_left' (Finset.sum_le_sum (fun j _ => H j)) _
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      -- Combine the nonnegative real scalar factors before multiplying by M.
      have C : ENNReal.ofReal (h⁻¹^2) * (d:ℝ≥0∞) * 4 = ENNReal.ofReal (4*(d:ℝ)/h^2) := by
        rw [show (d:ℝ≥0∞)=ENNReal.ofReal (d:ℝ) by simp,← ENNReal.ofReal_mul (by positivity)]
        rw [show (4:ℝ≥0∞)=ENNReal.ofReal (4:ℝ) by norm_num,← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [hh.ne'] <;> ring
      calc
        _ = (ENNReal.ofReal (h⁻¹^2) * (d:ℝ≥0∞) * 4)*M := by ac_rfl
        _ = _ := by rw [C]

theorem laplacian_lp_mem_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (f : Seq d) (hf : SeqMem h p f) : SeqMem h p (laplacian h f) := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable,?_⟩
  exact (laplacian_lp_bound_candidate h hh p hp f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)

end Hartley
