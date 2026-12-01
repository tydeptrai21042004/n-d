import Hartley.FiniteConvolution

open Filter
open scoped Topology BigOperators ENNReal
namespace Hartley

/-- A limit of uniformly bounded norm ratios satisfies the same bound.
    Used after the torus convergence theorem, not as a substitute for it. -/
theorem ratio_limit_upper {u : ℕ → ℝ} {L C : ℝ}
    (hu : Tendsto u atTop (𝓝 L)) (hb : ∀ᶠ n in atTop, u n ≤ C) : L ≤ C :=
  le_of_tendsto hu hb

/-- Exact equality of all finite character moments implies exact equality of
    every finite linear combination. The moment identities are explicit inputs. -/
theorem polynomial_moment_transfer {X : Type*} (s : Finset X)
    (c : X → ℂ) (A : ℕ → X → ℂ) (B : X → ℂ)
    (h : ∀ x ∈ s, ∃ N : ℕ, ∀ n ≥ N, A n x = B x) :
    ∃ N : ℕ, ∀ n ≥ N, (∑ x ∈ s, c x * A n x) = ∑ x ∈ s, c x * B x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun n hn => by simp⟩
  | @insert x s hx ih =>
    obtain ⟨N, hN⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨M, hM⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    refine ⟨max N M, fun n hn => ?_⟩
    rw [Finset.sum_insert hx, Finset.sum_insert hx,
      hN n (le_trans (le_max_left _ _) hn), hM n (le_trans (le_max_right _ _) hn)]

/-- A finite set of nonzero character frequencies eventually has no zero
    encoded frequency. This is the combinatorial half of torus convergence. -/
theorem eventually_nonzero_frequencies {d : ℕ} (s : Finset (Lattice d))
    (hs : ∀ x ∈ s, x ≠ 0) :
    ∃ B : ℕ, ∀ N ≥ B, ∀ x ∈ s, encode (N : ℤ) x ≠ 0 := by
  classical
  obtain ⟨B,hB⟩ := eventual_injection d (insert 0 s)
  refine ⟨B, fun N hN x hx he => hs x hx ?_⟩
  apply hB N hN (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self _ _)
  simpa [encode] using he

/-- Exact finite-support sharp-constant transfer at the level of inequalities.
    Unlike a postulated dimension-invariance theorem, this lemma only uses
    the explicit equality of the two ratios for each witness. -/
theorem ratio_sup_transfer {X Y : Type*} (R : X → ℝ≥0∞) (S : Y → ℝ≥0∞)
    (h : ∀ x, ∃ y, R x = S y) : (⨆ x, R x) ≤ ⨆ y, S y := by
  apply iSup_le
  intro x
  obtain ⟨y,hy⟩ := h x
  rw [hy]
  exact le_iSup S y

theorem ratio_sup_equivalence {X Y : Type*} (R : X → ℝ≥0∞) (S : Y → ℝ≥0∞)
    (h₁ : ∀ x, ∃ y, R x = S y) (h₂ : ∀ y, ∃ x, S y = R x) :
    (⨆ x, R x) = ⨆ y, S y :=
  le_antisymm (ratio_sup_transfer R S h₁) (ratio_sup_transfer S R h₂)

end Hartley
