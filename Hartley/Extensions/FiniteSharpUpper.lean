import Hartley.Extensions.CyclicGram
import Hartley.Extensions.FiniteGridExtras
import Hartley.WeightedReconstructionTarget

open scoped BigOperators ENNReal
namespace Hartley

/-- The normalized finite moment on the actual cyclic grid. -/
noncomputable def cyclicMoment {X : Type*} [Fintype X] (q : ℝ) (v : X → ℂ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ k, ‖v k‖ ^ q

section GenericGramDecidability

attribute [local instance] Classical.propDecidable

/-- Interpolation on the real Hartley matrix, using its proved Gram candidate.
No Hausdorff--Young bound is a premise. The generic Gram hypothesis is
 discharged below by the cyclic character identities. -/
theorem finite_HY_normalized_from_gram_candidate {X : Type*} [Fintype X] [Nonempty X]
    (A : X → X → ℝ) (M : ℝ) (hM : 0 ≤ M) (hA : ∀ i j, |A i j| ≤ M)
    (hG : ∀ i j, (∑ k, (A i k:ℂ)*(A j k:ℂ)) = if i=j then (Fintype.card X:ℂ) else 0)
    (p q : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (hq : 1 < q) (hpq : (q-1)*p=q)
    (f : X → ℂ) (hf : ∑ i, ‖f i‖ ^ p = 1) :
    (cyclicMoment q (finiteTransform A f)) ^ (1/q) ≤ M ^ (2/p-1) := by
  let K : X → X → ℂ := fun i j => (A i j : ℂ)
  let w : X → ℝ := fun _ => (Fintype.card X : ℝ)⁻¹
  have E (u : X → ℂ) : matrixApply K u = finiteTransform A u := by
    funext k
    unfold matrixApply K finiteTransform
    apply Finset.sum_congr rfl
    intro i hi; ring
  have HL2 (u : X → ℂ) : weightedPower w 2 (matrixApply K u) ≤ weightedPower (fun _ => 1) 2 u := by
    rw [E]
    simpa [weightedPower,w,Real.rpow_two,← Finset.mul_sum] using
      (finite_parseval_of_gram_candidate A hG u).le
  let θ := 2*(1-1/p)
  have hθ : θ ∈ Set.Icc (0:ℝ) 1 := by
    have H₁ : 1/p ≤ 1 := (div_le_one (by linarith)).2 hp.le
    have H₂ : 1/2 ≤ 1/p := (div_le_div_iff₀ (by norm_num) (by linarith)).2 (by linarith)
    constructor <;> dsimp [θ] <;> linarith
  have hc : p*(1-θ/2)=1 := by dsimp [θ]; field_simp [show p ≠ 0 by linarith]; ring
  have H := matrix_normalized_HY_candidate K w (by intro j; positivity) M hM
    (by intro i j; simpa [K,Complex.norm_real,Real.norm_eq_abs] using hA i j)
    HL2 p q θ hp hq hpq hθ hc f (by simpa [weightedPower] using hf)
  rw [E] at H
  have he : 1-θ=2/p-1 := by dsimp [θ]; ring
  rw [he] at H
  simpa [weightedPower,w,cyclicMoment,← Finset.mul_sum] using H

/-- Remove the unit-moment restriction by normalizing an arbitrary array. -/
theorem finite_HY_from_gram_candidate {X : Type*} [Fintype X] [Nonempty X]
    (A : X → X → ℝ) (M : ℝ) (hM : 0 ≤ M) (hA : ∀ i j, |A i j| ≤ M)
    (hG : ∀ i j, (∑ k, (A i k:ℂ)*(A j k:ℂ)) = if i=j then (Fintype.card X:ℂ) else 0)
    (p q : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (hq : 1 < q) (hpq : (q-1)*p=q)
    (f : X → ℂ) : (cyclicMoment q (finiteTransform A f))^(1/q) ≤
      M^(2/p-1) * (∑ i, ‖f i‖^p)^(1/p) := by
  classical
  let S := ∑ i, ‖f i‖^p
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  by_cases hs : S=0
  · have hf : f=0 := by
      funext i
      have H : ‖f i‖^p ≤ S := Finset.single_le_sum (fun j _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i)
      by_contra hn
      have H' := Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) p
      linarith
    subst f
    have hp0 : p ≠ 0 := by linarith
    have hq0 : q ≠ 0 := by linarith
    have hpInv : p⁻¹ ≠ 0 := inv_ne_zero hp0
    have hqInv : q⁻¹ ≠ 0 := inv_ne_zero hq0
    simp [cyclicMoment, finiteTransform, Real.zero_rpow hp0, Real.zero_rpow hq0,
      Real.zero_rpow hqInv, Real.zero_rpow hpInv]
  · let R := S^(1/p)
    have hR : 0 < R := Real.rpow_pos_of_pos (lt_of_le_of_ne hS (Ne.symm hs)) _
    have hRp : R^p=S := by
      unfold R
      rw [← Real.rpow_mul hS,one_div,inv_mul_cancel₀ (show p≠0 by linarith),Real.rpow_one]
    let x : X → ℂ := fun i => f i/(R:ℂ)
    have hx : ∑ i, ‖x i‖^p=1 := by
      have EP (i : X) : ‖x i‖^p = ‖f i‖^p / R^p := by
        dsimp only [x]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          Real.div_rpow (norm_nonneg _) hR.le]
      simp only [EP]
      rw [← Finset.sum_div]
      change S/R^p=1
      rw [hRp,div_self hs]
    have H := finite_HY_normalized_from_gram_candidate A M hM hA hG p q hp hp2 hq hpq x hx
    have E (k : X) : finiteTransform A x k = finiteTransform A f k/(R:ℂ) := by
      unfold finiteTransform x
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi; ring
    have EQ (k : X) : ‖finiteTransform A x k‖^q =
        ‖finiteTransform A f k‖^q / R^q := by
      rw [E, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
        Real.div_rpow (norm_nonneg _) hR.le]
    unfold cyclicMoment at H
    simp only [EQ] at H
    rw [← Finset.sum_div, ← mul_div_assoc] at H
    have hT : 0 ≤ (Fintype.card X:ℝ)⁻¹ * ∑ k, ‖finiteTransform A f k‖^q := by positivity
    rw [Real.div_rpow hT (Real.rpow_nonneg hR.le _),← Real.rpow_mul hR.le,
      show q*(1/q)=1 by field_simp [show q≠0 by linarith],Real.rpow_one] at H
    exact (div_le_iff₀ hR).mp H

end GenericGramDecidability

/-- Actual joint-phase finite-grid upper estimate (real moments). -/
theorem finiteJoint_HY_upper_v41_candidate (m d : ℕ) [NeZero m]
    (p q : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (hq : 1 < q) (hpq : (q-1)*p=q)
    (f : Grid m d → ℂ) :
    (cyclicMoment q (finiteTransform finiteJointKernel f))^(1/q) ≤
      2^(1/p-1/2:ℝ) * (∑ i, ‖f i‖^p)^(1/p) := by
  haveI : Nonempty (Grid m d) := ⟨0⟩
  have H := finite_HY_from_gram_candidate finiteJointKernel (Real.sqrt 2) (Real.sqrt_nonneg _)
    finiteJoint_abs_bound (fun i j => by by_cases h : i = j <;> simpa [Fintype.card_pi, ZMod.card, h] using cyclic_joint_gram_candidate i j)
    p q hp hp2 hq hpq f
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),show (1/2:ℝ)*(2/p-1)=1/p-1/2 by ring] at H
  exact H

/-- Actual separable finite-grid upper estimate (real moments). -/
theorem finiteSep_HY_upper_v41_candidate (m d : ℕ) [NeZero m]
    (p q : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (hq : 1 < q) (hpq : (q-1)*p=q)
    (f : Grid m d → ℂ) :
    (cyclicMoment q (finiteTransform finiteSepKernel f))^(1/q) ≤
      (2^(1/p-1/2:ℝ))^d * (∑ i, ‖f i‖^p)^(1/p) := by
  haveI : Nonempty (Grid m d) := ⟨0⟩
  have H := finite_HY_from_gram_candidate finiteSepKernel ((Real.sqrt 2)^d) (by positivity)
    finiteSep_abs_bound (fun i j => by by_cases h : i = j <;> simpa [Fintype.card_pi, ZMod.card, h] using cyclic_sep_gram_candidate i j)
    p q hp hp2 hq hpq f
  have E : ((Real.sqrt 2)^d)^(2/p-1) = (2^(1/p-1/2:ℝ))^d := by
    rw [← Real.rpow_natCast (Real.sqrt 2) d,← Real.rpow_mul (Real.sqrt_nonneg _),mul_comm (d:ℝ),
      Real.rpow_mul (Real.sqrt_nonneg _),Real.rpow_natCast,Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),show (1/2:ℝ)*(2/p-1)=1/p-1/2 by ring]
  rw [E] at H
  exact H

/-- The p=1 estimate in pointwise form, with no normalization premise. -/
theorem finite_HY_one_candidate {X : Type*} [Fintype X] (A : X → X → ℝ)
    (M : ℝ) (hA : ∀ i j, |A i j| ≤ M) (f : X → ℂ) (k : X) :
    ‖finiteTransform A f k‖ ≤ M * ∑ i, ‖f i‖ := by
  unfold finiteTransform
  calc
    _ ≤ ∑ i, ‖f i*(A i k:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i, M*‖f i‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm M]
      exact mul_le_mul_of_nonneg_left (hA i k) (norm_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

/-- The point mass at a maximum kernel entry attains the p=1 constant. -/
theorem finite_HY_one_witness_candidate {X : Type*} [Fintype X] (A : X → X → ℝ)
    (n k : X) : ∃ f : X → ℂ, (∑ i, ‖f i‖)=1 ∧ ‖finiteTransform A f k‖=|A n k| := by
  classical
  let f : X → ℂ := fun i => if i=n then 1 else 0
  refine ⟨f,?_,?_⟩
  · have E (i : X) : ‖f i‖ = if i = n then (1 : ℝ) else 0 := by
      by_cases hi : i = n <;> simp [f, hi]
    simp only [E]
    simp
  · have E (i : X) : f i * (A i k : ℂ) = if i = n then (A n k : ℂ) else 0 := by
      by_cases hi : i = n
      · subst i; simp [f]
      · simp [f, hi]
    unfold finiteTransform
    simp only [E]
    simp [Complex.norm_real, Real.norm_eq_abs]

/-- Actual sharp p=1 witnesses at all positive multiples of eight. -/
theorem finite_HY_one_grid_witnesses_candidate (l d : ℕ) [NeZero (8*l)] (hl : 0 < l) :
    (∃ (f : Grid (8*l) (d+1) → ℂ) (k : Grid (8*l) (d+1)), (∑ i, ‖f i‖)=1 ∧ ‖finiteTransform finiteJointKernel f k‖=Real.sqrt 2) ∧
    (∃ (f : Grid (8*l) (d+1) → ℂ) (k : Grid (8*l) (d+1)), (∑ i, ‖f i‖)=1 ∧ ‖finiteTransform finiteSepKernel f k‖=(Real.sqrt 2)^(d+1)) := by
  let a : Fin (2*l) := ⟨0,by omega⟩
  let u : Fin (2*l) × Grid (8*l) d := (a,0)
  let v : Fin (d+1) → Fin (2*l) := fun _ => a
  obtain ⟨f,hf,hval⟩ := finite_HY_one_witness_candidate finiteJointKernel
    (Fin.cons (l : ZMod (8*l)) (fun _ : Fin d => 0)) (jointResidueGrid l d u)
  obtain ⟨g,hg,hval'⟩ := finite_HY_one_witness_candidate finiteSepKernel
    (fun _ : Fin (d+1) => (l : ZMod (8*l))) (sepResidueGrid l (d+1) v)
  rw [jointResidueGrid_max_candidate l d hl u] at hval
  rw [sepResidueGrid_max_candidate l (d+1) hl v] at hval'
  exact ⟨⟨f,_,hf,hval⟩,⟨g,_,hg,hval'⟩⟩

end Hartley
