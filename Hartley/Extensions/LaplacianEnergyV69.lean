import Hartley.Extensions.LaplacianTaylorV69
import Hartley.Extensions.HeatCompleteV66

open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace
namespace Hartley

/-- Absolute summability of products follows from 2ab ≤ a²+b². -/
theorem squareSummable_pair_v69_candidate {X : Type*} (f g : X → ℂ)
    (hf : Summable (fun n => ‖f n‖^2)) (hg : Summable (fun n => ‖g n‖^2)) :
    Summable (fun n => f n * (starRingEnd ℂ) (g n)) := by
  apply ((hf.add hg).div_const (2:ℝ)).of_norm_bounded
  intro n
  rw [norm_mul,Complex.norm_conj]
  nlinarith [sq_nonneg (‖f n‖-‖g n‖)]

set_option maxHeartbeats 1500000 in
/-- A single-edge summation-by-parts identity, on the infinite lattice.
Translation reindexes an absolutely convergent series, not a truncated box. -/
theorem edge_energy_v69_candidate {d : ℕ} (f : Seq d) (v : Lattice d)
    (hf : Summable (fun n => ‖f n‖^2)) :
    (∑' n, (2*f n-f (n+v)-f (n-v))*(starRingEnd ℂ) (f n)) =
    ((∑' n, (‖f (n+v)-f n‖^2 : ℝ)):ℂ) := by
  let e : Lattice d ≃ Lattice d := {
    toFun := fun n => n+v
    invFun := fun n => n-v
    left_inv := by
      intro n
      change (n+v)-v=n
      simp
    right_inv := by
      intro n
      change (n-v)+v=n
      simp }
  have hp : Summable (fun n => ‖f (n+v)‖^2) := by
    change Summable ((fun n : Lattice d => ‖f n‖^2) ∘ e)
    exact e.summable_iff.mpr hf
  have hm : Summable (fun n => ‖f (n-v)‖^2) := by
    change Summable ((fun n : Lattice d => ‖f n‖^2) ∘ e.symm)
    exact e.symm.summable_iff.mpr hf
  have A := squareSummable_pair_v69_candidate f f hf hf
  have B := squareSummable_pair_v69_candidate (fun n => f (n+v)) f hp hf
  have C := squareSummable_pair_v69_candidate (fun n => f (n-v)) f hm hf
  have D := squareSummable_pair_v69_candidate f (fun n => f (n+v)) hf hp
  have E := squareSummable_pair_v69_candidate (fun n => f (n+v)) (fun n => f (n+v)) hp hp
  have reindex1 : (∑' n, f (n+v)*(starRingEnd ℂ) (f (n+v))) = ∑' n, f n*(starRingEnd ℂ) (f n) :=
    e.tsum_eq (fun n : Lattice d => f n * (starRingEnd ℂ) (f n))
  have reindex2 : (∑' n, f n*(starRingEnd ℂ) (f (n+v))) = ∑' n, f (n-v)*(starRingEnd ℂ) (f n) := by
    calc
      _ = ∑' n, f (e.symm n)*(starRingEnd ℂ) (f (e.symm n+v)) := (e.symm.tsum_eq (fun n : Lattice d => f n * (starRingEnd ℂ) (f (n+v)))).symm
      _ = _ := by
        apply tsum_congr
        intro n
        change f (n-v)*(starRingEnd ℂ) (f ((n-v)+v)) = f (n-v)*(starRingEnd ℂ) (f n)
        rw [sub_add_cancel]
  have point (n : Lattice d) : ((‖f (n+v)-f n‖^2 : ℝ):ℂ) =
      f (n+v)*(starRingEnd ℂ) (f (n+v)) + f n*(starRingEnd ℂ) (f n) -
      f (n+v)*(starRingEnd ℂ) (f n) - f n*(starRingEnd ℂ) (f (n+v)) := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    simp only [map_sub]
    ring
  rw [show (fun n => (2*f n-f (n+v)-f (n-v))*(starRingEnd ℂ) (f n)) =
    (fun n => 2*(f n*(starRingEnd ℂ) (f n))-f (n+v)*(starRingEnd ℂ) (f n)-f (n-v)*(starRingEnd ℂ) (f n)) by funext n; ring]
  rw [((A.mul_left 2).sub B).tsum_sub C,(A.mul_left 2).tsum_sub B,tsum_mul_left]
  rw [Complex.ofReal_tsum]
  simp_rw [point]
  rw [((E.add A).sub B).tsum_sub D,(E.add A).tsum_sub B,E.tsum_add A,reindex1,reindex2]
  ring

set_option maxHeartbeats 1500000 in
/-- The exact physical energy, with the manuscript's complex inner-product
convention linear in the first argument. Both sides are actual infinite sums. -/
theorem laplacian_energy_v69_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 2 f) :
    (h:ℂ)^d * (∑' n, (-laplacian h f n)*(starRingEnd ℂ) (f n)) =
      ((h^d/h^2 * ∑ j : Fin d, ∑' n, ‖f (n+basisVec j)-f n‖^2 : ℝ):ℂ) := by
  classical
  have S := seq_square_summable_candidate h hh f hf
  let u : Fin d → Lattice d → ℂ := fun j n =>
    (2*f n-f (n+basisVec j)-f (n-basisVec j))*(starRingEnd ℂ) (f n)
  have hu (j : Fin d) : Summable (u j) := by
    let v := basisVec j
    let e : Lattice d ≃ Lattice d := {
      toFun := fun n => n+v
      invFun := fun n => n-v
      left_inv := by
        intro n
        change (n+v)-v=n
        simp
      right_inv := by
        intro n
        change (n-v)+v=n
        simp }
    have A := squareSummable_pair_v69_candidate f f S S
    have hp : Summable (fun n => ‖f (n+v)‖^2) := by
      change Summable ((fun n : Lattice d => ‖f n‖^2) ∘ e)
      exact e.summable_iff.mpr S
    have hm : Summable (fun n => ‖f (n-v)‖^2) := by
      change Summable ((fun n : Lattice d => ‖f n‖^2) ∘ e.symm)
      exact e.symm.summable_iff.mpr S
    have B := squareSummable_pair_v69_candidate (fun n => f (n+v)) f hp S
    have C := squareSummable_pair_v69_candidate (fun n => f (n-v)) f hm S
    apply (((A.mul_left 2).sub B).sub C).congr
    intro n; dsimp [u,v]; ring
  have E : (fun n => (-laplacian h f n)*(starRingEnd ℂ) (f n)) =
      fun n => ((h:ℂ)⁻¹^2)*(∑ j, u j n) := by
    funext n
    unfold laplacian u
    calc
      _ = ((h:ℂ)⁻¹^2) * (∑ j, -(f (n+basisVec j)+f (n-basisVec j)-2*f n)) * (starRingEnd ℂ) (f n) := by rw [Finset.sum_neg_distrib]; ring
      _ = _ := by
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        ring
  rw [E, tsum_mul_left, tsum_finite_sign_exchange_candidate Finset.univ u (fun j _ => hu j)]
  simp_rw [u,edge_energy_v69_candidate f _ S]
  push_cast
  have hz : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp [hz] <;> ring

/-- Nonnegativity follows from the exact energy identity, rather than from
an assumption on an abstract multiplier. -/
theorem laplacian_energy_nonnegative_v69_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 2 f) :
    0 ≤ ((h:ℂ)^d * (∑' n, (-laplacian h f n)*(starRingEnd ℂ) (f n))).re := by
  rw [laplacian_energy_v69_candidate h hh f hf,Complex.ofReal_re]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _ => tsum_nonneg (fun n => sq_nonneg _)))

/-- Semigroup law in the actual bounded operator algebra, on all real times. -/
theorem boundedOrbit_semigroup_v69_candidate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E) (s t : ℝ) :
    NormedSpace.exp ℝ ((s+t) • A) = NormedSpace.exp ℝ (s • A) * NormedSpace.exp ℝ (t • A) := by
  have hc : Commute (s • A) (t • A) := by
    change (s • A)*(t • A) = (t • A)*(s • A)
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,map_smul,smul_smul]
    rw [mul_comm s t]
  rw [add_smul]
  first | exact NormedSpace.exp_add_of_commute ℝ hc | exact NormedSpace.exp_add_of_commute hc

end Hartley
