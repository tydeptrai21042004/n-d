import Hartley.SignedSeries

open scoped BigOperators ENNReal
namespace Hartley

/-- Finite output locations are preserved exactly under a map intertwining
all four signed locations. This is a set equality, not just an inclusion. -/
theorem hartleyOutput_image {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] [DecidableEq Y] (s t : Finset X) (e : X → Y)
    (hloc : ∀ j x y, e (hartleyLoc j x y) = hartleyLoc j (e x) (e y)) :
    (hartleyOutput s t).image e = hartleyOutput (s.image e) (t.image e) := by
  classical
  ext k
  constructor
  · intro hk
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hk
    unfold hartleyOutput at hz
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨x,hx,hxz⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hxz
    rw [hloc]
    exact hartleyOutput_mem (s.image e) (t.image e) j (e x)
      (Finset.mem_image.mpr ⟨x,hx,rfl⟩) (e y) (Finset.mem_image.mpr ⟨y,hy,rfl⟩)
  · intro hk
    unfold hartleyOutput at hk
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨u,hu,huk⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp huk
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨hartleyLoc j x y, hartleyOutput_mem s t j x hx y hy, hloc j x y⟩

/-- Atomic Young ratio with counting measure, real finite exponents and
canonical finite output set. The zero-denominator value uses Lean's division.
For p,q,r ≥ 1 and nonzero supported inputs this is the usual finite ratio.
Identification with measure-theoretic seqNorm is a separate obligation. -/
noncomputable def finiteYoungRatio {X : Type*} [AddCommGroup X] [DecidableEq X]
    (p q r : ℝ) (s t : Finset X) (f g : X → ℂ) (c : Fin 4 → ℂ) : ℝ :=
  finitePNorm 1 r (hartleyOutput s t) (signedPair s t id hartleyLoc c f g) /
    (finitePNorm 1 p s f * finitePNorm 1 q t g)

/-- Exact ratio preservation, including the numerator, for every admissible
finite compression. No Young inequality or optimal norm equality assumed. -/
theorem finiteYoungRatio_push {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] [DecidableEq Y] (p q r : ℝ) (s t : Finset X)
    (e : X → Y) (f g : X → ℂ) (c : Fin 4 → ℂ)
    (hs : Set.InjOn e (↑s : Set X)) (ht : Set.InjOn e (↑t : Set X))
    (hu : Set.InjOn e (↑(hartleyOutput s t) : Set X))
    (hloc : ∀ j x y, e (hartleyLoc j x y) = hartleyLoc j (e x) (e y)) :
    finiteYoungRatio p q r (s.image e) (t.image e) (atomicPush s e f) (atomicPush t e g) c =
      finiteYoungRatio p q r s t f g c := by
  classical
  unfold finiteYoungRatio
  rw [← hartleyOutput_image s t e hloc]
  rw [← signed_pair_commutes s t (hartleyOutput s t) e hartleyLoc hartleyLoc c f g
    hs ht hu (hartleyOutput_mem s t) hloc]
  rw [atomic_pnorm_preserved (hartleyOutput s t) e _ 1 r hu,
    atomic_pnorm_preserved s e f 1 p hs, atomic_pnorm_preserved t e g 1 q ht]

/-- Axis embedding used for the reverse dimension inequality. -/
def axisEmbed (d : ℕ) (k : ℤ) : Lattice (d+1) := fun j => if j = 0 then k else 0

theorem axisEmbed_injective (d : ℕ) : Function.Injective (axisEmbed d) := by
  intro x y h
  simpa [axisEmbed] using congrFun h (0 : Fin (d+1))

theorem axisEmbed_loc (d : ℕ) (j : Fin 4) (x y : ℤ) :
    axisEmbed d (hartleyLoc j x y) = hartleyLoc j (axisEmbed d x) (axisEmbed d y) := by
  funext i
  fin_cases j <;> by_cases hi : i = 0 <;> simp [hartleyLoc, axisEmbed, hi]

/-- Each multidimensional finite ratio has an equal integer ratio. -/
theorem finiteYoungRatio_encode {d : ℕ} (p q r : ℝ) (s t : Finset (Lattice d))
    (f g : Seq d) (c : Fin 4 → ℂ) :
    ∃ N : ℕ, finiteYoungRatio p q r (s.image (encode (N : ℤ))) (t.image (encode (N : ℤ)))
      (atomicPush s (encode (N : ℤ)) f) (atomicPush t (encode (N : ℤ)) g) c =
      finiteYoungRatio p q r s t f g c := by
  obtain ⟨B,hB⟩ := simultaneous_encoding s t (hartleyOutput s t)
  obtain ⟨hs,ht,hu⟩ := hB B le_rfl
  exact ⟨B, finiteYoungRatio_push p q r s t (encode (B : ℤ)) f g c hs ht hu (encode_hartleyLoc _)⟩

/-- Supremum over the concrete atomic finite ratios. The use of ENNReal
avoids a conditional real supremum over a potentially unbounded family. -/
noncomputable def atomicYoungConstant (X : Type*) [AddCommGroup X] [DecidableEq X]
    (p q r : ℝ) (c : Fin 4 → ℂ) : ℝ≥0∞ :=
  ⨆ (s : Finset X) (t : Finset X) (f : X → ℂ) (g : X → ℂ),
    ENNReal.ofReal (finiteYoungRatio p q r s t f g c)

/-- Every individual finite ratio is bounded by the defined supremum. -/
theorem finiteYoungRatio_le_constant {X : Type*} [AddCommGroup X] [DecidableEq X]
    (p q r : ℝ) (s t : Finset X) (f g : X → ℂ) (c : Fin 4 → ℂ) :
    ENNReal.ofReal (finiteYoungRatio p q r s t f g c) ≤ atomicYoungConstant X p q r c := by
  unfold atomicYoungConstant
  exact le_trans (le_iSup (fun g' : X → ℂ => ENNReal.ofReal (finiteYoungRatio p q r s t f g' c)) g)
    (le_trans (le_iSup (fun f' : X → ℂ => ⨆ g', ENNReal.ofReal (finiteYoungRatio p q r s t f' g' c)) f)
      (le_trans (le_iSup (fun t' : Finset X => ⨆ (f' : X → ℂ) (g' : X → ℂ),
        ENNReal.ofReal (finiteYoungRatio p q r s t' f' g' c)) t)
        (le_iSup (fun s' : Finset X => ⨆ (t' : Finset X) (f' : X → ℂ) (g' : X → ℂ),
          ENNReal.ofReal (finiteYoungRatio p q r s' t' f' g' c)) s)))

/-- Dimension invariance of the actual finite atomic counting-norm constant,
for every four-location coefficient system, including both Hartley products.
This is not the full manuscript theorem: weighted measure norms, infinite
exponents and extension from finite to general inputs are still open. -/
theorem atomicYoungConstant_dimension (d : ℕ) (p q r : ℝ) (c : Fin 4 → ℂ) :
    atomicYoungConstant (Lattice (d+1)) p q r c = atomicYoungConstant ℤ p q r c := by
  classical
  apply le_antisymm
  · unfold atomicYoungConstant
    apply iSup_le; intro s
    apply iSup_le; intro t
    apply iSup_le; intro f
    apply iSup_le; intro g
    obtain ⟨N,hN⟩ := finiteYoungRatio_encode p q r s t f g c
    rw [← hN]
    exact finiteYoungRatio_le_constant p q r _ _ _ _ c
  · unfold atomicYoungConstant
    apply iSup_le; intro s
    apply iSup_le; intro t
    apply iSup_le; intro f
    apply iSup_le; intro g
    have he := axisEmbed_injective d
    have H := finiteYoungRatio_push p q r s t (axisEmbed d) f g c
      he.injOn he.injOn he.injOn (axisEmbed_loc d)
    rw [← H]
    exact finiteYoungRatio_le_constant p q r _ _ _ _ c

end Hartley
