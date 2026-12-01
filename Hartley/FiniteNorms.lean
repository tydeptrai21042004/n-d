import Hartley.FiniteTransport

open scoped BigOperators
namespace Hartley

/-- Weighted moments on a finite support, before taking the p-th root. -/
noncomputable def finiteMoment {X : Type*} (w p : ℝ) (s : Finset X)
    (f : X → ℂ) : ℝ := w * ∑ x ∈ s, Real.rpow ‖f x‖ p

/-- Injective compression preserves every finite moment, including arbitrary real p. -/
theorem atomic_moment_preserved {X Y : Type*} [DecidableEq Y]
    (s : Finset X) (e : X → Y) (f : X → ℂ) (w p : ℝ)
    (he : Set.InjOn e (↑s : Set X)) :
    finiteMoment w p (s.image e) (atomicPush s e f) = finiteMoment w p s f := by
  classical
  unfold finiteMoment
  congr 1
  rw [Finset.sum_image (fun x hx y hy h => he hx hy h)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [atomicPush_at_injective s e f he x hx]

/-- Uniform bounds are preserved in both directions, even for empty support. -/
theorem atomic_uniform_iff {X Y : Type*} [DecidableEq Y]
    (s : Finset X) (e : X → Y) (f : X → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (he : Set.InjOn e (↑s : Set X)) :
    (∀ y, ‖atomicPush s e f y‖ ≤ M) ↔ (∀ x ∈ s, ‖f x‖ ≤ M) := by
  classical
  constructor
  · intro h x hx
    simpa only [atomicPush_at_injective s e f he x hx] using h (e x)
  · intro h y
    by_cases hy : y ∈ s.image e
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [atomicPush_at_injective s e f he x hx]
      exact h x hx
    · rw [atomicPush_off_image s e f y (fun x hx hxy => hy (Finset.mem_image.mpr ⟨x,hx,hxy⟩))]
      simpa using hM

/-- The finite p norm using the manuscript's counting weight. -/
noncomputable def finitePNorm {X : Type*} (w p : ℝ) (s : Finset X)
    (f : X → ℂ) : ℝ := Real.rpow (finiteMoment w p s f) (1/p)

theorem atomic_pnorm_preserved {X Y : Type*} [DecidableEq Y]
    (s : Finset X) (e : X → Y) (f : X → ℂ) (w p : ℝ)
    (he : Set.InjOn e (↑s : Set X)) :
    finitePNorm w p (s.image e) (atomicPush s e f) = finitePNorm w p s f := by
  unfold finitePNorm
  rw [atomic_moment_preserved s e f w p he]

/-- Elementary weighted embedding at the ℓ¹→ℓ∞ endpoint. -/
theorem weighted_l1_controls_coordinate {X : Type*} (s : Finset X)
    (f : X → ℂ) (w : ℝ) (hw : 0 < w) (x : X) (hx : x ∈ s) :
    ‖f x‖ ≤ (w * ∑ y ∈ s, ‖f y‖) / w := by
  have H : ‖f x‖ ≤ ∑ y ∈ s, ‖f y‖ :=
    Finset.single_le_sum (fun y _ => norm_nonneg (f y)) hx
  have E : (w * ∑ y ∈ s, ‖f y‖) / w = ∑ y ∈ s, ‖f y‖ := by
    field_simp [ne_of_gt hw]
  rw [E]
  exact H

/-- The ℓ² squared norm of an involutive pair is unchanged by Hartley mixing. -/
theorem pair_mix_energy (x y : ℂ) :
    Complex.normSq (a*x+b*y) + Complex.normSq (a*y+b*x) =
      Complex.normSq x + Complex.normSq y := by
  simp [Complex.normSq_apply, a, b, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im] <;> ring

end Hartley
