import Hartley.FiniteTransforms
import Hartley.Convolution

open scoped BigOperators
namespace Hartley

/-- Arbitrary finite pair kernels commute with injective reindexing of both inputs. -/
theorem atomic_bilinear_reindex {X Y : Type*} [DecidableEq Y]
    (s t : Finset X) (e : X → Y) (f g : X → ℂ) (W : Y → Y → ℂ)
    (hs : Set.InjOn e (↑s : Set X)) (ht : Set.InjOn e (↑t : Set X)) :
    (∑ u ∈ s.image e, ∑ v ∈ t.image e,
      atomicPush s e f u * atomicPush t e g v * W u v) =
    ∑ x ∈ s, ∑ y ∈ t, f x * g y * W (e x) (e y) := by
  classical
  rw [Finset.sum_image (fun x hx y hy h => hs hx hy h)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_image (fun x hx y hy h => ht hx hy h)]
  apply Finset.sum_congr rfl
  intro y hy
  rw [atomicPush_at_injective s e f hs x hx, atomicPush_at_injective t e g ht y hy]

/-- Finite-support Fourier convolution agrees with the atomic pair expansion. -/
theorem convF_finsupp_atomic {d : ℕ} (h : ℝ) (f g : FinSeq d) (n : Lattice d) :
    convF h f g n = (h : ℂ)^d * pairPush f.support g.support id f g n := by
  classical
  unfold convF pairPush
  congr 1
  rw [tsum_eq_sum (s := f.support)]
  · apply Finset.sum_congr rfl
    intro x hx
    by_cases hy : n-x ∈ g.support
    · rw [Finset.sum_eq_single (n-x)]
      · have H : x + (n-x) = n := by abel
        simp [id, H]
      · intro y _ hne
        have H : x+y ≠ n := by
          intro he
          apply hne
          exact (eq_sub_iff_add_eq).2 (by simpa [add_comm] using he)
        simp [id, H]
      · exact fun H => (H hy).elim
    · have hz : g (n-x) = 0 := by simpa [Finsupp.mem_support_iff] using hy
      rw [hz, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro y hys
      have H : x+y ≠ n := by
        intro he
        apply hy
        have E : y = n-x := (eq_sub_iff_add_eq).2 (by simpa [add_comm] using he)
        simpa only [← E] using hys
      simp [id, H]
  · intro x hx
    have hz : f x = 0 := by simpa [Finsupp.mem_support_iff] using hx
    simp [hz]

/-- Both input supports can use the same integer encoding. -/
theorem simultaneous_encoding {d : ℕ} (s t u : Finset (Lattice d)) :
    ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
      Set.InjOn (encode (N : ℤ)) (↑s : Set (Lattice d)) ∧
      Set.InjOn (encode (N : ℤ)) (↑t : Set (Lattice d)) ∧
      Set.InjOn (encode (N : ℤ)) (↑u : Set (Lattice d)) := by
  classical
  obtain ⟨B,hB⟩ := eventual_injection d (s ∪ t ∪ u)
  refine ⟨B, fun N hN => ⟨?_, ?_, ?_⟩⟩
  · intro x hx y hy hxy
    exact hB N hN (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
      (Finset.mem_union_left _ (Finset.mem_union_left _ hy)) hxy
  · intro x hx y hy hxy
    exact hB N hN (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
      (Finset.mem_union_left _ (Finset.mem_union_right _ hy)) hxy
  · intro x hx y hy hxy
    exact hB N hN (Finset.mem_union_right _ hx) (Finset.mem_union_right _ hy) hxy

end Hartley
