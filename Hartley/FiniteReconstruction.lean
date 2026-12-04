import Hartley.FiniteInversion
import Hartley.WeightedMatrix

open scoped BigOperators
namespace Hartley

/-- Actual finite inverse operator with its cardinality normalization, on
complex errors (not just real rows). -/
theorem finiteInverse_weighted_upper {X : Type*} [Fintype X] [Nonempty X]
    (A : X → X → ℝ) (w : X → ℝ) (E : X → ℂ)
    (_hw : ∀ k, 0 ≤ w k) (hE : ∀ k, ‖E k‖ ≤ w k) (n : X) :
    ‖finiteInverse A E n‖ ≤ (Fintype.card X : ℝ)⁻¹ * rowBound (A n) w := by
  unfold finiteInverse rowBound
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ k, ‖E k * (A n k : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ k, w k * |A n k| := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hE k) (abs_nonneg _)

/-- The maximizing sign witness is a genuine complex input to finiteInverse. -/
theorem finiteInverse_weighted_attained {X : Type*} [Fintype X] [Nonempty X]
    (A : X → X → ℝ) (w : X → ℝ) (hw : ∀ k, 0 ≤ w k) (n : X) :
    ∃ E : X → ℂ, (∀ k, ‖E k‖ ≤ w k) ∧
      ‖finiteInverse A E n‖ = (Fintype.card X : ℝ)⁻¹ * rowBound (A n) w := by
  let e := signWitness (A n) w
  refine ⟨fun k => (e k : ℂ), ?_, ?_⟩
  · intro k
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact witness_admissible _ _ hw k
  · have H : finiteInverse A (fun k => (e k : ℂ)) n =
        (((Fintype.card X : ℝ)⁻¹ * rowApply (A n) e : ℝ) : ℂ) := by
      unfold finiteInverse rowApply
      push_cast
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [H, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), weighted_row_attained _ _ hw]

/-- Sharp weighted bound in the manuscript's normalized inverse formula:
maximizing row, universal complex-input upper bound, and attaining input. -/
theorem finiteInverse_weighted_exact {X : Type*} [Fintype X] [Nonempty X]
    (A : X → X → ℝ) (w : X → ℝ) (hw : ∀ k, 0 ≤ w k) :
    ∃ n : X, (∀ i, rowBound (A i) w ≤ rowBound (A n) w) ∧
      (∀ E : X → ℂ, (∀ k, ‖E k‖ ≤ w k) → ∀ i,
        ‖finiteInverse A E i‖ ≤ (Fintype.card X : ℝ)⁻¹ * rowBound (A n) w) ∧
      (∃ E : X → ℂ, (∀ k, ‖E k‖ ≤ w k) ∧
        ‖finiteInverse A E n‖ = (Fintype.card X : ℝ)⁻¹ * rowBound (A n) w) := by
  obtain ⟨n,hmax,_,_⟩ := weighted_matrix_sharp A w hw
  refine ⟨n,hmax,?_,finiteInverse_weighted_attained A w hw n⟩
  intro E hE i
  exact (finiteInverse_weighted_upper A w E hw hE i).trans
    (mul_le_mul_of_nonneg_left (hmax i) (inv_nonneg.mpr (Nat.cast_nonneg _)))

/-- Sparse error bound with the actual normalization. -/
theorem finiteInverse_sparse {X : Type*} [Fintype X] [Nonempty X]
    (A : X → X → ℝ) (E : X → ℂ) (S : Finset X) (M δ : ℝ)
    (_hM : 0 ≤ M) (hδ : 0 ≤ δ) (hA : ∀ n k, |A n k| ≤ M)
    (hE : ∀ k, ‖E k‖ ≤ δ) (hs : ∀ k ∉ S, E k = 0) (n : X) :
    ‖finiteInverse A E n‖ ≤ (Fintype.card X : ℝ)⁻¹ * ((S.card : ℝ)*M*δ) := by
  classical
  unfold finiteInverse
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  have H : (∑ k, E k * (A n k : ℂ)) = ∑ k ∈ S, E k * (A n k : ℂ) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro k hk hks
    rw [hs k hks, zero_mul]
  rw [H]
  calc
    _ ≤ ∑ k ∈ S, ‖E k * (A n k : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ S, M*δ := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm M δ]
      exact mul_le_mul (hE k) (hA n k) (abs_nonneg _) hδ
    _ = _ := by simp [mul_assoc]

theorem finiteJoint_abs_bound {m d : ℕ} [NeZero m] (n k : Grid m d) :
    |finiteJointKernel n k| ≤ Real.sqrt 2 := cas_abs_bound _

theorem finiteSep_abs_bound {m d : ℕ} [NeZero m] (n k : Grid m d) :
    |finiteSepKernel n k| ≤ (Real.sqrt 2)^d := by
  unfold finiteSepKernel
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _j : Fin d, Real.sqrt 2 := by
      apply Finset.prod_le_prod
      · intro j hj; exact abs_nonneg _
      · intro j hj; exact cas_abs_bound _
    _ = _ := by simp

/-- Paper's two concrete sparse upper estimates. Sharp cardinality witnesses
for all multiples of eight remain a separate obligation. -/
theorem finiteHartley_sparse_upper {m d : ℕ} [NeZero m]
    (E : Grid m d → ℂ) (S : Finset (Grid m d)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hE : ∀ k, ‖E k‖ ≤ δ) (hs : ∀ k ∉ S, E k = 0) (n : Grid m d) :
    ‖finiteInverse finiteJointKernel E n‖ ≤ (Fintype.card (Grid m d) : ℝ)⁻¹ * ((S.card : ℝ)*Real.sqrt 2*δ) ∧
    ‖finiteInverse finiteSepKernel E n‖ ≤ (Fintype.card (Grid m d) : ℝ)⁻¹ * ((S.card : ℝ)*(Real.sqrt 2)^d*δ) :=
  ⟨finiteInverse_sparse _ E S _ δ (Real.sqrt_nonneg _) hδ finiteJoint_abs_bound hE hs n,
    finiteInverse_sparse _ E S _ δ (pow_nonneg (Real.sqrt_nonneg _) _) hδ finiteSep_abs_bound hE hs n⟩

end Hartley
