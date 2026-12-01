import Hartley.EncodingInjectivity

open scoped BigOperators
namespace Hartley

/-! Finite atomic sums avoid any use of an unproved infinite-series interchange.
    These lemmas are the finite algebraic layer of convolution compression. -/

noncomputable def atomicPush {X Y : Type*} [DecidableEq Y]
    (s : Finset X) (e : X → Y) (f : X → ℂ) (y : Y) : ℂ :=
  ∑ x ∈ s, if e x = y then f x else 0

theorem atomicPush_at_injective {X Y : Type*} [DecidableEq Y]
    (s : Finset X) (e : X → Y) (f : X → ℂ)
    (he : Set.InjOn e (↑s : Set X)) (x : X) (hx : x ∈ s) :
    atomicPush s e f (e x) = f x := by
  classical
  unfold atomicPush
  rw [Finset.sum_eq_single x]
  · simp
  · intro y hy hne
    have h : e y ≠ e x := fun h => hne (he hy hx h)
    simp [h]
  · intro h
    exact (h hx).elim

theorem atomicPush_off_image {X Y : Type*} [DecidableEq Y]
    (s : Finset X) (e : X → Y) (f : X → ℂ) (y : Y)
    (hy : ∀ x ∈ s, e x ≠ y) : atomicPush s e f y = 0 := by
  unfold atomicPush
  apply Finset.sum_eq_zero
  intro x hx
  simp [hy x hx]

/-- The exact pushforward of a weighted pair sum through an additive map.
    No injectivity is needed for this identity; collisions are accumulated. -/
noncomputable def pairPush {X Y : Type*} [Add X] [DecidableEq Y]
    (s t : Finset X) (e : X → Y) (f g : X → ℂ) (k : Y) : ℂ :=
  ∑ x ∈ s, ∑ y ∈ t, if e (x+y) = k then f x * g y else 0

theorem pairPush_additive {X Y : Type*} [Add X] [Add Y] [DecidableEq Y]
    (s t : Finset X) (e : X → Y) (he : ∀ x y, e (x+y) = e x + e y)
    (f g : X → ℂ) (k : Y) :
    pairPush s t e f g k =
      ∑ x ∈ s, ∑ y ∈ t, if e x + e y = k then f x * g y else 0 := by
  unfold pairPush
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  rw [he]

/-- The Hartley finite pair expansion has four signed output locations. -/
noncomputable def hartleyAtomic {X Y : Type*} [AddCommGroup X] [DecidableEq Y]
    (s t : Finset X) (e : X → Y) (f g : X → ℂ) (k : Y) : ℂ :=
  (∑ x ∈ s, ∑ y ∈ t, f x * g y *
    ((if e (x+y) = k then (1:ℂ) else 0) +
     (if e (x-y) = k then 1 else 0) +
     (if e (y-x) = k then 1 else 0) -
     (if e (-x-y) = k then 1 else 0))) / 2

noncomputable def mixedAtomic {X Y : Type*} [AddCommGroup X] [DecidableEq Y]
    (s t : Finset X) (e : X → Y) (f g : X → ℂ) (k : Y) : ℂ :=
  (∑ x ∈ s, ∑ y ∈ t, f x * g y *
    ((if e (x+y) = k then (1:ℂ) else 0) +
     (if e (y-x) = k then 1 else 0) +
     Complex.I * (if e (-x-y) = k then 1 else 0) -
     Complex.I * (if e (x-y) = k then 1 else 0))) / 2

theorem hartleyAtomic_encode {d : ℕ} (N : ℤ) (s t : Finset (Lattice d))
    (f g : Seq d) (k : ℤ) :
    hartleyAtomic s t (encode N) f g k =
    (∑ x ∈ s, ∑ y ∈ t, f x * g y *
      ((if encode N x + encode N y = k then (1:ℂ) else 0) +
       (if encode N x - encode N y = k then 1 else 0) +
       (if encode N y - encode N x = k then 1 else 0) -
       (if -encode N x - encode N y = k then 1 else 0))) / 2 := by
  unfold hartleyAtomic
  simp only [sub_eq_add_neg, encode_add, encode_neg]

theorem mixedAtomic_encode {d : ℕ} (N : ℤ) (s t : Finset (Lattice d))
    (f g : Seq d) (k : ℤ) :
    mixedAtomic s t (encode N) f g k =
    (∑ x ∈ s, ∑ y ∈ t, f x * g y *
      ((if encode N x + encode N y = k then (1:ℂ) else 0) +
       (if encode N y - encode N x = k then 1 else 0) +
       Complex.I * (if -encode N x - encode N y = k then 1 else 0) -
       Complex.I * (if encode N x - encode N y = k then 1 else 0))) / 2 := by
  unfold mixedAtomic
  simp only [sub_eq_add_neg, encode_add, encode_neg]

end Hartley
