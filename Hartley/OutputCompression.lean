import Hartley.AnalyticReduction

open scoped BigOperators
namespace Hartley

/-- A general finite bilinear kernel with finitely many signed output locations.
    This models the Fourier, Hartley and mixed atomic pair expansions. -/
noncomputable def signedPair {X Y J : Type*} [DecidableEq Y] [Fintype J]
    (s t : Finset X) (e : X → Y) (loc : J → X → X → X)
    (c : J → ℂ) (f g : X → ℂ) (k : Y) : ℂ :=
  ∑ x ∈ s, ∑ y ∈ t, f x * g y * (∑ j, if e (loc j x y) = k then c j else 0)

/-- At each output location in U, compression creates no spurious collisions
    when the encoding is injective on U. -/
theorem signed_pair_recover {X Y J : Type*} [DecidableEq X] [DecidableEq Y] [Fintype J]
    (s t U : Finset X) (e : X → Y) (loc : J → X → X → X)
    (c : J → ℂ) (f g : X → ℂ) (z : X)
    (he : Set.InjOn e (↑U : Set X)) (hz : z ∈ U)
    (hU : ∀ j x, x ∈ s → ∀ y, y ∈ t → loc j x y ∈ U) :
    signedPair s t e loc c f g (e z) = signedPair s t id loc c f g z := by
  classical
  unfold signedPair
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have H : e (loc j x y) = e z ↔ loc j x y = z :=
    ⟨he (hU j x hx y hy) hz, congrArg e⟩
  simp only [H, id_eq]

/-- Outside the encoded output set, all atomic coefficients vanish. -/
theorem signed_pair_off_image {X Y J : Type*} [DecidableEq X] [DecidableEq Y] [Fintype J]
    (s t U : Finset X) (e : X → Y) (loc : J → X → X → X)
    (c : J → ℂ) (f g : X → ℂ) (k : Y)
    (hk : k ∉ U.image e) (hU : ∀ j x, x ∈ s → ∀ y, y ∈ t → loc j x y ∈ U) :
    signedPair s t e loc c f g k = 0 := by
  classical
  unfold signedPair
  apply Finset.sum_eq_zero
  intro x hx
  apply Finset.sum_eq_zero
  intro y hy
  have H : ∀ j, e (loc j x y) ≠ k := by
    intro j hj
    exact hk (Finset.mem_image.mpr ⟨loc j x y, hU j x hx y hy, hj⟩)
  simp [H]

/-- Complete atomic output pushforward, with the support and injection
    hypotheses made explicit rather than assumed as target theorems. -/
theorem signed_pair_push {X Y J : Type*} [DecidableEq X] [DecidableEq Y] [Fintype J]
    (s t U : Finset X) (e : X → Y) (loc : J → X → X → X)
    (c : J → ℂ) (f g : X → ℂ)
    (he : Set.InjOn e (↑U : Set X))
    (hU : ∀ j x, x ∈ s → ∀ y, y ∈ t → loc j x y ∈ U) :
    atomicPush U e (signedPair s t id loc c f g) = signedPair s t e loc c f g := by
  classical
  funext k
  by_cases hk : k ∈ U.image e
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hk
    rw [atomicPush_at_injective U e _ he z hz]
    exact (signed_pair_recover s t U e loc c f g z he hz hU).symm
  · rw [atomicPush_off_image U e _ k (fun z hz hzk => hk (Finset.mem_image.mpr ⟨z,hz,hzk⟩))]
    exact (signed_pair_off_image s t U e loc c f g k hk hU).symm

/-- Reindex the two compressed inputs using their actual finite images. -/
theorem signed_pair_inputs {X Y J : Type*} [DecidableEq X] [DecidableEq Y] [Fintype J]
    (s t : Finset X) (e : X → Y) (loc : J → X → X → X)
    (loc' : J → Y → Y → Y) (c : J → ℂ) (f g : X → ℂ)
    (hs : Set.InjOn e (↑s : Set X)) (ht : Set.InjOn e (↑t : Set X))
    (hloc : ∀ j x y, e (loc j x y) = loc' j (e x) (e y)) :
    signedPair s t e loc c f g =
      signedPair (s.image e) (t.image e) id loc' c (atomicPush s e f) (atomicPush t e g) := by
  classical
  funext k
  unfold signedPair
  symm
  calc
    _ = ∑ x ∈ s, ∑ y ∈ t, f x * g y * (∑ j, if loc' j (e x) (e y) = k then c j else 0) := by
      simpa only [id_eq] using atomic_bilinear_reindex s t e f g
        (fun u v => ∑ j, if loc' j u v = k then c j else 0) hs ht
    _ = _ := by simp only [hloc]

/-- The resulting commuting diagram for finite signed bilinear products. -/
theorem signed_pair_commutes {X Y J : Type*} [DecidableEq X] [DecidableEq Y] [Fintype J]
    (s t U : Finset X) (e : X → Y) (loc : J → X → X → X)
    (loc' : J → Y → Y → Y) (c : J → ℂ) (f g : X → ℂ)
    (hs : Set.InjOn e (↑s : Set X)) (ht : Set.InjOn e (↑t : Set X))
    (he : Set.InjOn e (↑U : Set X))
    (hU : ∀ j x, x ∈ s → ∀ y, y ∈ t → loc j x y ∈ U)
    (hloc : ∀ j x y, e (loc j x y) = loc' j (e x) (e y)) :
    atomicPush U e (signedPair s t id loc c f g) =
      signedPair (s.image e) (t.image e) id loc' c (atomicPush s e f) (atomicPush t e g) :=
  (signed_pair_push s t U e loc c f g he hU).trans
    (signed_pair_inputs s t e loc loc' c f g hs ht hloc)

/-- Four output locations of the joint-phase and mixed Hartley products. -/
def hartleyLoc {X : Type*} [AddCommGroup X] (j : Fin 4) (x y : X) : X :=
  if j = 0 then x+y else if j = 1 then x-y else if j = 2 then y-x else -x-y

noncomputable def hartleyCoeff (j : Fin 4) : ℂ := if j = 3 then -1/2 else 1/2
noncomputable def mixedCoeff (j : Fin 4) : ℂ :=
  if j = 0 then 1/2 else if j = 1 then -Complex.I/2 else if j = 2 then 1/2 else Complex.I/2

theorem encode_hartleyLoc {d : ℕ} (N : ℤ) (j : Fin 4) (x y : Lattice d) :
    encode N (hartleyLoc j x y) = hartleyLoc j (encode N x) (encode N y) := by
  fin_cases j <;> simp [hartleyLoc, sub_eq_add_neg, encode_add, encode_neg]

/-- Finite set of all possible signed pair output locations. -/
def hartleyOutput {X : Type*} [AddCommGroup X] [DecidableEq X]
    (s t : Finset X) : Finset X :=
  (Finset.univ : Finset (Fin 4)).biUnion (fun j => s.biUnion (fun x => t.image (hartleyLoc j x)))

theorem hartleyOutput_mem {X : Type*} [AddCommGroup X] [DecidableEq X]
    (s t : Finset X) (j : Fin 4) (x : X) (hx : x ∈ s) (y : X) (hy : y ∈ t) :
    hartleyLoc j x y ∈ hartleyOutput s t := by
  unfold hartleyOutput
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_biUnion.mpr
    ⟨x,hx,Finset.mem_image.mpr ⟨y,hy,rfl⟩⟩⟩

/-- A single encoding works for both Hartley coefficient systems.
    This is the finite signed-pair commuting theorem, not yet the full `K` identity. -/
theorem signed_hartley_eventual_compression {d : ℕ} (s t : Finset (Lattice d))
    (f g : Seq d) : ∃ B : ℕ, ∀ N ≥ B, ∀ c : Fin 4 → ℂ,
    atomicPush (hartleyOutput s t) (encode (N : ℤ)) (signedPair s t id hartleyLoc c f g) =
      signedPair (s.image (encode (N : ℤ))) (t.image (encode (N : ℤ))) id hartleyLoc c
        (atomicPush s (encode (N : ℤ)) f) (atomicPush t (encode (N : ℤ)) g) := by
  classical
  obtain ⟨B,hB⟩ := simultaneous_encoding s t (hartleyOutput s t)
  refine ⟨B, fun N hN c => ?_⟩
  obtain ⟨hs,ht,hu⟩ := hB N hN
  exact signed_pair_commutes s t (hartleyOutput s t) (encode (N : ℤ)) hartleyLoc hartleyLoc c f g
    hs ht hu (hartleyOutput_mem s t) (encode_hartleyLoc (N : ℤ))

end Hartley
