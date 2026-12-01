import Hartley.Algebra

open scoped BigOperators
namespace Hartley

/-- Real finite-matrix inverse formula, with normalization built into A if desired. -/
noncomputable def rowApply {K : Type*} [Fintype K] (A e : K → ℝ) : ℝ := ∑ k, A k * e k
noncomputable def rowBound {K : Type*} [Fintype K] (A b : K → ℝ) : ℝ := ∑ k, b k * |A k|

theorem finite_abs_sum_le {K : Type*} (s : Finset K) (f : K → ℝ) :
    |∑ k ∈ s, f k| ≤ ∑ k ∈ s, |f k| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (abs_add_le _ _).trans (add_le_add_left ih _)

theorem weighted_row_upper {K : Type*} [Fintype K] (A b e : K → ℝ)
    (he : ∀ k, |e k| ≤ b k) : |rowApply A e| ≤ rowBound A b := by
  unfold rowApply rowBound
  calc
    _ ≤ ∑ k, |A k * e k| := finite_abs_sum_le Finset.univ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul, mul_comm (b k)]
      exact mul_le_mul_of_nonneg_left (he k) (abs_nonneg _)

noncomputable def signWitness {K : Type*} (A b : K → ℝ) (k : K) : ℝ :=
  if 0 ≤ A k then b k else -b k

theorem witness_admissible {K : Type*} (A b : K → ℝ) (hb : ∀ k, 0 ≤ b k) :
    ∀ k, |signWitness A b k| ≤ b k := by
  intro k
  by_cases h : 0 ≤ A k <;> simp [signWitness, h, abs_of_nonneg (hb k)]

theorem weighted_row_attained {K : Type*} [Fintype K] (A b : K → ℝ)
    (hb : ∀ k, 0 ≤ b k) : |rowApply A (signWitness A b)| = rowBound A b := by
  have h : rowApply A (signWitness A b) = rowBound A b := by
    unfold rowApply rowBound
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hA : 0 ≤ A k
    · simp [signWitness, hA, abs_of_nonneg hA, mul_comm]
    · simp [signWitness, hA, abs_of_neg (lt_of_not_ge hA)] <;> ring
  rw [h, abs_of_nonneg]
  unfold rowBound
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hb k) (abs_nonneg _))

/-- Actual mathematical nearest-integer rule; ties go toward +∞. -/
noncomputable def nearest (x : ℝ) : ℤ := ⌊x + 1/2⌋

theorem nearest_error (x : ℝ) : |x - (nearest x : ℝ)| ≤ 1/2 := by
  have hlo := Int.floor_le (x + 1/2)
  have hhi := Int.lt_floor_add_one (x + 1/2)
  unfold nearest
  apply abs_le.mpr
  constructor <;> linarith

noncomputable def quantize (Δ u pred : ℝ) : ℝ := pred + Δ * (nearest ((u-pred)/Δ) : ℝ)

theorem quantize_error (Δ ε u pred : ℝ) (hΔ : 0 < Δ) (hε : Δ ≤ 2*ε) :
    |u - quantize Δ u pred| ≤ ε := by
  have h := nearest_error ((u-pred)/Δ)
  have heq : u - quantize Δ u pred = Δ * ((u-pred)/Δ - (nearest ((u-pred)/Δ) : ℝ)) := by
    unfold quantize
    field_simp [ne_of_gt hΔ] <;> ring
  rw [heq, abs_mul, abs_of_pos hΔ]
  calc
    _ ≤ Δ * (1/2) := mul_le_mul_of_nonneg_left h hΔ.le
    _ ≤ ε := by linarith

/-- At each refinement, old samples are preserved; new samples are rounded
    relative to arbitrary deterministic predictions from the old reconstruction. -/
noncomputable def refine {X : Type*} (G : Finset X) (u old pred : X → ℝ) (Δ : ℝ) : X → ℝ := by
  classical
  exact fun x => if x ∈ G then old x else quantize Δ (u x) (pred x)

theorem refine_error {X : Type*} (G H : Finset X) (u old pred : X → ℝ)
    (Δ ε : ℝ) (hΔ : 0 < Δ) (hε : Δ ≤ 2*ε)
    (hold : ∀ x ∈ G, |u x - old x| ≤ ε) :
    ∀ x ∈ H, |u x - refine G u old pred Δ x| ≤ ε := by
  classical
  intro x hx
  by_cases hg : x ∈ G
  · simpa [refine, hg] using hold x hg
  · simpa [refine, hg] using quantize_error Δ ε (u x) (pred x) hΔ hε

noncomputable def reconstruct {X : Type*} (G : ℕ → Finset X) (u initial : X → ℝ)
    (P : ℕ → (X → ℝ) → X → ℝ) (Δ : ℝ) : ℕ → X → ℝ
  | 0 => initial
  | j+1 => let old := reconstruct G u initial P Δ j
           refine (G j) u old (P (j+1) old) Δ

/-- prop:comp-closed-loop, pointwise finite-grid formulation, exact arithmetic. -/
theorem closed_loop {X : Type*} (G : ℕ → Finset X) (u initial : X → ℝ)
    (P : ℕ → (X → ℝ) → X → ℝ) (Δ ε : ℝ)
    (hΔ : 0 < Δ) (hε : Δ ≤ 2*ε)
    (h0 : ∀ x ∈ G 0, |u x - initial x| ≤ ε) :
    ∀ j, ∀ x ∈ G j, |u x - reconstruct G u initial P Δ j x| ≤ ε := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    exact refine_error (G j) (G (j+1)) u (reconstruct G u initial P Δ j)
      (P (j+1) (reconstruct G u initial P Δ j)) Δ ε hΔ hε ih

theorem minimax_midrange (lo hi : ℝ) (h : lo ≤ hi) (c : ℝ) :
    (hi-lo)/2 ≤ max (hi-c) (c-lo) := by
  have h₁ := le_max_left (hi-c) (c-lo)
  have h₂ := le_max_right (hi-c) (c-lo)
  linarith

theorem minimax_midrange_attained (lo hi : ℝ) :
    max (hi-(hi+lo)/2) ((hi+lo)/2-lo) = (hi-lo)/2 := by
  have h₁ : hi-(hi+lo)/2 = (hi-lo)/2 := by ring
  have h₂ : (hi+lo)/2-lo = (hi-lo)/2 := by ring
  rw [h₁, h₂, max_self]

/-- The exact arithmetic portion of the improved lower bound. -/
theorem four_thirds_rational :
    ((3/2 : ℚ) + 2*(1/8) + 6*(1/8)^2 + (3/2)*(1/8)^4) / (1+1/16)^3 = 15107/9826 := by
  norm_num

theorem four_thirds_improvement : (3/2 : ℚ) < 15107/9826 := by norm_num

end Hartley
