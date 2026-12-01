import Hartley.OutputCompression

open scoped BigOperators
namespace Hartley

/-- Each signed output location is a bijective function of the second input.
The inverse at an output z is given explicitly. -/
def hartleyPreimage {X : Type*} [AddCommGroup X] (j : Fin 4) (x z : X) : X :=
  if j = 0 then z-x else if j = 1 then x-z else if j = 2 then z+x else -z-x

theorem hartleyLoc_preimage_iff {X : Type*} [AddCommGroup X]
    (j : Fin 4) (x y z : X) : hartleyLoc j x y = z ↔ y = hartleyPreimage j x z := by
  fin_cases j
  · change x+y = z ↔ y = z-x
    constructor
    · intro h
      rw [← h]; abel
    · intro h
      rw [h]; abel
  · change x-y = z ↔ y = x-z
    constructor
    · intro h
      rw [← h]; abel
    · intro h
      rw [h]; abel
  · change y-x = z ↔ y = z+x
    constructor
    · intro h
      rw [← h]; abel
    · intro h
      rw [h]; abel
  · change -x-y = z ↔ y = -z-x
    constructor
    · intro h
      rw [← h]; abel
    · intro h
      rw [h]; abel

/-- Evaluate a finite indicator sum at the unique matching input. -/
theorem supported_lookup {X : Type*} [DecidableEq X] (t : Finset X)
    (g : X → ℂ) (hg : ∀ y ∉ t, g y = 0) (v : X) (c : ℂ) :
    (∑ y ∈ t, g y * (if y = v then c else 0)) = g v * c := by
  classical
  by_cases hv : v ∈ t
  · rw [Finset.sum_eq_single v]
    · simp
    · intro y hy hne
      simp [hne]
    · intro h
      exact (h hv).elim
  · rw [hg v hv, zero_mul]
    apply Finset.sum_eq_zero
    intro y hy
    have hne : y ≠ v := fun h => hv (h ▸ hy)
    simp [hne]

/-- Exact finite signed-pair expansion, with no summability hypotheses
hidden in the theorem statement. The support condition is elementary. -/
theorem signedPair_lookup {X : Type*} [AddCommGroup X] [DecidableEq X]
    (s t : Finset X) (f g : X → ℂ) (hg : ∀ y ∉ t, g y = 0)
    (c : Fin 4 → ℂ) (z : X) :
    signedPair s t id hartleyLoc c f g z =
      ∑ x ∈ s, f x * ∑ j : Fin 4, g (hartleyPreimage j x z) * c j := by
  classical
  unfold signedPair
  apply Finset.sum_congr rfl
  intro x hx
  calc
    _ = ∑ y ∈ t, f x * (∑ j : Fin 4, g y * (if hartleyLoc j x y = z then c j else 0)) := by
      apply Finset.sum_congr rfl
      intro y hy
      simp only [id_eq, Finset.mul_sum, mul_assoc]
    _ = f x * (∑ j : Fin 4, ∑ y ∈ t, g y * (if hartleyLoc j x y = z then c j else 0)) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      simp only [hartleyLoc_preimage_iff]
      exact supported_lookup t g hg (hartleyPreimage j x z) (c j)

/-- Generic direct series on an additive commutative group. This makes the
integer target and the lattice source instances of the same definition. -/
noncomputable def signedSeries {X : Type*} [AddCommGroup X]
    (c : Fin 4 → ℂ) (f g : X → ℂ) (z : X) : ℂ :=
  ∑' x, f x * ∑ j : Fin 4, g (hartleyPreimage j x z) * c j

theorem signedSeries_eq_pair {X : Type*} [AddCommGroup X] [DecidableEq X]
    (s t : Finset X) (f g : X → ℂ) (hs : ∀ x ∉ s, f x = 0)
    (ht : ∀ y ∉ t, g y = 0) (c : Fin 4 → ℂ) :
    signedSeries c f g = signedPair s t id hartleyLoc c f g := by
  classical
  funext z
  unfold signedSeries
  rw [signedPair_lookup s t f g ht c z]
  apply tsum_eq_sum
  intro x hx
  simp [hs x hx]

/-- Pointwise identification of the manuscript's two kernels with the
four weighted preimages. -/
theorem hartley_preimage_sum {X : Type*} [AddCommGroup X] (g : X → ℂ) (x z : X) :
    (∑ j : Fin 4, g (hartleyPreimage j x z) * hartleyCoeff j) =
      (g (z-x) + g (x-z) + g (z+x) - g (-z-x)) / 2 := by
  simp [Fin.sum_univ_succ, hartleyPreimage, hartleyCoeff] <;> ring

theorem mixed_preimage_sum {X : Type*} [AddCommGroup X] (g : X → ℂ) (x z : X) :
    (∑ j : Fin 4, g (hartleyPreimage j x z) * mixedCoeff j) =
      (g (z-x) + g (z+x) + Complex.I * g (-z-x) - Complex.I * g (x-z)) / 2 := by
  simp [Fin.sum_univ_succ, hartleyPreimage, mixedCoeff] <;> ring

/-- The direct Hartley series equals the signed-pair product at finite support,
with the original h^d normalization. -/
theorem convH_supported_pair {d : ℕ} (h : ℝ) (s t : Finset (Lattice d))
    (f g : Seq d) (hs : ∀ x ∉ s, f x = 0) (ht : ∀ y ∉ t, g y = 0) (z : Lattice d) :
    convH h f g z = (h : ℂ)^d * signedPair s t id hartleyLoc hartleyCoeff f g z := by
  classical
  unfold convH
  rw [show (∑' x, f x * (g (z-x) + g (x-z) + g (z+x) - g (-z-x))) =
      ∑ x ∈ s, f x * (g (z-x) + g (x-z) + g (z+x) - g (-z-x)) by
    apply tsum_eq_sum
    intro x hx
    simp [hs x hx]]
  rw [signedPair_lookup s t f g ht hartleyCoeff z]
  simp only [hartley_preimage_sum]
  -- distribute the scalar over the original finite sum
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

theorem convHF_supported_pair {d : ℕ} (h : ℝ) (s t : Finset (Lattice d))
    (f g : Seq d) (hs : ∀ x ∉ s, f x = 0) (ht : ∀ y ∉ t, g y = 0) (z : Lattice d) :
    convHF h f g z = (h : ℂ)^d * signedPair s t id hartleyLoc mixedCoeff f g z := by
  classical
  unfold convHF
  rw [show (∑' x, f x * (g (z-x) + g (z+x) + Complex.I*g (-z-x) - Complex.I*g (x-z))) =
      ∑ x ∈ s, f x * (g (z-x) + g (z+x) + Complex.I*g (-z-x) - Complex.I*g (x-z)) by
    apply tsum_eq_sum
    intro x hx
    simp [hs x hx]]
  rw [signedPair_lookup s t f g ht mixedCoeff z]
  simp only [mixed_preimage_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

end Hartley
