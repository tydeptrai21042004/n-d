import Hartley.Reconstruction

open scoped BigOperators
namespace Hartley

/-- For a maximizing row, its sign witness attains the global box-constrained
    operator bound, with no optimization assumptions beyond finite row indices. -/
theorem weighted_matrix_sharp {R K : Type*} [Fintype R] [Nonempty R] [Fintype K]
    (A : R → K → ℝ) (b : K → ℝ) (hb : ∀ k, 0 ≤ b k) :
    ∃ r : R, (∀ i, rowBound (A i) b ≤ rowBound (A r) b) ∧
      (∀ e : K → ℝ, (∀ k, |e k| ≤ b k) → ∀ i,
        |rowApply (A i) e| ≤ rowBound (A r) b) ∧
      (∃ e : K → ℝ, (∀ k, |e k| ≤ b k) ∧
        |rowApply (A r) e| = rowBound (A r) b) := by
  classical
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset R)
    (fun i => rowBound (A i) b) Finset.univ_nonempty
  have H : ∀ i, rowBound (A i) b ≤ rowBound (A r) b :=
    fun i => hmax i (Finset.mem_univ i)
  refine ⟨r, H, ?_, signWitness (A r) b, witness_admissible _ _ hb, weighted_row_attained _ _ hb⟩
  intro e he i
  exact (weighted_row_upper (A i) b e he).trans (H i)

/-- Sparse row bound before Hartley-specific kernel maxima are substituted. -/
theorem sparse_row_bound {K : Type*} [Fintype K] (s : Finset K)
    (A e : K → ℝ) (M δ : ℝ) (hM : 0 ≤ M) (_hδ : 0 ≤ δ)
    (hA : ∀ k, |A k| ≤ M) (he : ∀ k, |e k| ≤ δ)
    (hs : ∀ k, k ∉ s → e k = 0) :
    |rowApply A e| ≤ (s.card : ℝ) * M * δ := by
  classical
  have H : rowApply A e = ∑ k ∈ s, A k * e k := by
    unfold rowApply
    symm
    apply Finset.sum_subset (Finset.subset_univ s)
    intro k hk hn
    rw [hs k hn, mul_zero]
  rw [H]
  calc
    _ ≤ ∑ k ∈ s, |A k * e k| := finite_abs_sum_le s _
    _ ≤ ∑ _k ∈ s, M * δ := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      exact mul_le_mul (hA k) (he k) (abs_nonneg _) hM
    _ = _ := by simp [mul_assoc]

/-- Minimax center controls every residual in the interval. -/
theorem midpoint_interval_error (lo hi x : ℝ) (hl : lo ≤ x) (hh : x ≤ hi) :
    |x-(hi+lo)/2| ≤ (hi-lo)/2 := by
  apply abs_le.mpr
  constructor <;> linarith

theorem midpoint_quantized_error (lo hi x η : ℝ) (hl : lo ≤ x) (hh : x ≤ hi)
    (hη : 0 < η) :
    |x - quantize η ((hi+lo)/2) 0| ≤ (hi-lo)/2 + η/2 := by
  have H := quantize_error η (η/2) ((hi+lo)/2) 0 hη (by linarith)
  calc
    _ = |(x-(hi+lo)/2) + ((hi+lo)/2 - quantize η ((hi+lo)/2) 0)| := by congr 1; ring
    _ ≤ |x-(hi+lo)/2| + |(hi+lo)/2 - quantize η ((hi+lo)/2) 0| := abs_add_le _ _
    _ ≤ _ := add_le_add (midpoint_interval_error lo hi x hl hh) H

/-- Old samples are unchanged, in addition to the pointwise error theorem. -/
theorem reconstruct_preserves_old {X : Type*} (G : ℕ → Finset X)
    (u initial : X → ℝ) (P : ℕ → (X → ℝ) → X → ℝ) (Δ : ℝ)
    (j : ℕ) (x : X) (hx : x ∈ G j) :
    reconstruct G u initial P Δ (j+1) x = reconstruct G u initial P Δ j x := by
  classical
  simp [reconstruct, refine, hx]

end Hartley
