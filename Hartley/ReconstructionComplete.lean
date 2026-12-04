import Hartley.FiniteReconstruction
import Hartley.CountingNorms

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-- Exact weighted reconstruction with the actual counting-measure infinity
norm and actual coefficient-box supremum. The maximum over rows is expressed
as a finite supremum, which is attained by finiteInverse_weighted_exact. -/
theorem finiteInverse_weighted_sup_candidate {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (A : X → X → ℝ) (b : X → ℝ)
    (hb : ∀ k, 0 ≤ b k) :
    (⨆ E : {E : X → ℂ // ∀ k, ‖E k‖ ≤ b k}, eLpNorm (finiteInverse A E.val) ⊤ Measure.count) =
    ⨆ n : X, ENNReal.ofReal ((Fintype.card X : ℝ)⁻¹ * rowBound (A n) b) := by
  classical
  obtain ⟨n,hm,hup,E,hE,heq⟩ := finiteInverse_weighted_exact A b hb
  apply le_antisymm
  · apply iSup_le
    intro e
    rw [count_norm_top]
    apply iSup_le
    intro i
    rw [← ofReal_norm_eq_enorm]
    exact (ENNReal.ofReal_le_ofReal (hup e.val e.property i)).trans
      (le_iSup (fun j : X => ENNReal.ofReal ((Fintype.card X : ℝ)⁻¹ * rowBound (A j) b)) n)
  · apply iSup_le
    intro i
    have H := le_iSup (fun e : {E : X → ℂ // ∀ k, ‖E k‖ ≤ b k} =>
      eLpNorm (finiteInverse A e.val) ⊤ Measure.count) ⟨E,hE⟩
    rw [count_norm_top] at H
    have Hn := le_iSup (fun j => (‖finiteInverse A E j‖ₑ : ℝ≥0∞)) n
    rw [← ofReal_norm_eq_enorm,heq] at Hn
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hm i)
      (inv_nonneg.mpr (Nat.cast_nonneg _)))).trans (Hn.trans H)

/-- Sparse sharpness at a row with s entries of maximum modulus. This
isolates the residue-class cardinality obligation from the exact witness. -/
theorem finiteInverse_sparse_attainment {X : Type*} [Fintype X] [Nonempty X]
    (A : X → X → ℝ) (n : X) (S : Finset X) (M δ : ℝ) (_hM : 0 < M) (hδ : 0 ≤ δ)
    (hS : ∀ k ∈ S, |A n k| = M) :
    ∃ E : X → ℂ, (∀ k, ‖E k‖ ≤ δ) ∧ (∀ k ∉ S, E k = 0) ∧
      ‖finiteInverse A E n‖ = (Fintype.card X : ℝ)⁻¹ * ((S.card : ℝ)*M*δ) := by
  classical
  let w : X → ℝ := fun k => if k ∈ S then δ else 0
  have hw : ∀ k, 0 ≤ w k := by intro k; simp only [w]; split_ifs <;> positivity
  obtain ⟨E,hE,he⟩ := finiteInverse_weighted_attained A w hw n
  refine ⟨E,?_,?_,?_⟩
  · intro k
    apply (hE k).trans
    simp only [w]
    split_ifs <;> linarith
  · intro k hk
    have H : ‖E k‖ ≤ 0 := by simpa only [w,if_neg hk] using hE k
    exact norm_le_zero_iff.mp H
  · rw [he]
    congr 1
    unfold rowBound
    calc
      (∑ k, w k * |A n k|) = ∑ k ∈ S, w k*|A n k| := by
        symm
        apply Finset.sum_subset (Finset.subset_univ S)
        intro k hk hks; simp [w,hks]
      _ = ∑ _k ∈ S, δ*M := by
        apply Finset.sum_congr rfl
        intro k hk; simp [w,hk,hS k hk]
      _ = (S.card : ℝ)*M*δ := by simp; ring

/-- Finite-grid supremum for real errors (including the empty-grid convention). -/
noncomputable def gridError {X : Type*} (G : Finset X) (u v : X → ℝ) : ℝ≥0∞ :=
  ⨆ x : {x : X // x ∈ G}, ENNReal.ofReal |u x.val-v x.val|

theorem gridError_le_iff {X : Type*} (G : Finset X) (u v : X → ℝ) (ε : ℝ) (he : 0 ≤ ε) :
    gridError G u v ≤ ENNReal.ofReal ε ↔ ∀ x ∈ G, |u x-v x| ≤ ε := by
  unfold gridError
  constructor
  · intro H x hx
    have Hx := (le_iSup (fun x : {x : X // x ∈ G} => ENNReal.ofReal |u x.val-v x.val|) ⟨x,hx⟩).trans H
    exact (ENNReal.ofReal_le_ofReal_iff he).mp Hx
  · intro H
    exact iSup_le (fun x => ENNReal.ofReal_le_ofReal (H x.val x.property))

/-- Exact closed-loop statement in finite-grid sup norm, with nested grids
and preservation of old samples. -/
theorem closed_loop_sup_candidate {X : Type*} (G : ℕ → Finset X) (u initial : X → ℝ)
    (P : ℕ → (X → ℝ) → X → ℝ) (Δ ε : ℝ) (hΔ : 0 < Δ) (hε : Δ ≤ 2*ε)
    (hnested : Monotone G) (h0 : gridError (G 0) u initial ≤ ENNReal.ofReal ε) :
    (∀ j, gridError (G j) u (reconstruct G u initial P Δ j) ≤ ENNReal.ofReal ε) ∧
    (∀ j k, j ≤ k → ∀ x ∈ G j, reconstruct G u initial P Δ k x = reconstruct G u initial P Δ j x) := by
  have he : 0 ≤ ε := by linarith
  constructor
  · intro j
    apply (gridError_le_iff _ _ _ _ he).2
    exact closed_loop G u initial P Δ ε hΔ hε ((gridError_le_iff _ _ _ _ he).1 h0) j
  · intro j k hjk x hx
    induction k, hjk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [reconstruct_preserves_old G u initial P Δ k x (hnested hk hx), ih]

end Hartley
