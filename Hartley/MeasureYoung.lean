import Hartley.SummableTransforms
import Hartley.Targets

open scoped BigOperators ENNReal
open MeasureTheory
namespace Hartley

/-- Concrete finitely supported inputs, including a proof of vanishing off support. -/
structure SupportedInput (X : Type*) where
  support : Finset X
  value : X → ℂ
  vanishes : ∀ x ∉ support, value x = 0

noncomputable def SupportedInput.push {X Y : Type*} [DecidableEq Y]
    (e : X → Y) (f : SupportedInput X) : SupportedInput Y where
  support := f.support.image e
  value := atomicPush f.support e f.value
  vanishes := by
    intro y hy
    exact atomicPush_off_image f.support e f.value y
      (fun x hx hxy => hy (Finset.mem_image.mpr ⟨x,hx,hxy⟩))

/-- The finite pair product has the explicit signed output support. -/
theorem signedPair_supported {X : Type*} [AddCommGroup X] [DecidableEq X]
    (s t : Finset X) (f g : X → ℂ) (c : Fin 4 → ℂ) (z : X)
    (hz : z ∉ hartleyOutput s t) : signedPair s t id hartleyLoc c f g z = 0 := by
  apply signed_pair_off_image s t (hartleyOutput s t) id hartleyLoc c f g z
  · simpa using hz
  · exact hartleyOutput_mem s t

/-- Actual counting-measure norm ratio, for finite inputs and all nonzero
exponents. It is not the previous real finite-moment surrogate. -/
noncomputable def measureYoungRatio {X : Type*} [AddCommGroup X] [DecidableEq X]
    [MeasurableSpace X] (p q r : ℝ≥0∞) (c : Fin 4 → ℂ)
    (f g : SupportedInput X) : ℝ≥0∞ :=
  eLpNorm (signedPair f.support g.support id hartleyLoc c f.value g.value) r Measure.count /
    (eLpNorm f.value p Measure.count * eLpNorm g.value q Measure.count)

/-- Norm ratio preservation for the exact counting norm, including infinity. -/
theorem measureYoungRatio_push {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] [DecidableEq Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [Countable X] [Countable Y]
    (p q r : ℝ≥0∞) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (c : Fin 4 → ℂ) (e : X → Y) (f g : SupportedInput X)
    (hs : Set.InjOn e (↑f.support : Set X)) (ht : Set.InjOn e (↑g.support : Set X))
    (hu : Set.InjOn e (↑(hartleyOutput f.support g.support) : Set X))
    (hloc : ∀ j x y, e (hartleyLoc j x y) = hartleyLoc j (e x) (e y)) :
    measureYoungRatio p q r c (f.push e) (g.push e) = measureYoungRatio p q r c f g := by
  classical
  unfold measureYoungRatio
  change eLpNorm (signedPair (f.support.image e) (g.support.image e) id hartleyLoc c
      (atomicPush f.support e f.value) (atomicPush g.support e g.value)) r Measure.count /
    (eLpNorm (atomicPush f.support e f.value) p Measure.count *
      eLpNorm (atomicPush g.support e g.value) q Measure.count) = _
  rw [← signed_pair_commutes f.support g.support (hartleyOutput f.support g.support) e
    hartleyLoc hartleyLoc c f.value g.value hs ht hu (hartleyOutput_mem f.support g.support) hloc]
  rw [atomic_count_norm _ e _ r hr hu (signedPair_supported _ _ _ _ _),
    atomic_count_norm _ e _ p hp hs f.vanishes, atomic_count_norm _ e _ q hq ht g.vanishes]

noncomputable def measureYoungConstant (X : Type*) [AddCommGroup X] [DecidableEq X]
    [MeasurableSpace X] (p q r : ℝ≥0∞) (c : Fin 4 → ℂ) : ℝ≥0∞ :=
  ⨆ (f : SupportedInput X) (g : SupportedInput X), measureYoungRatio p q r c f g

/-- Two-way dimension invariance at h=1 using actual counting norms. No
assumption of a Young bound, interpolation, or prior dimension theorem. -/
theorem measureYoungConstant_dimension (d : ℕ) (p q r : ℝ≥0∞)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (c : Fin 4 → ℂ) :
    measureYoungConstant (Lattice (d+1)) p q r c = measureYoungConstant ℤ p q r c := by
  classical
  apply le_antisymm
  · unfold measureYoungConstant
    apply iSup_le; intro f
    apply iSup_le; intro g
    obtain ⟨B,hB⟩ := simultaneous_encoding f.support g.support (hartleyOutput f.support g.support)
    obtain ⟨hs,ht,hu⟩ := hB B le_rfl
    let e := encode (d := d+1) (B : ℤ)
    have H := measureYoungRatio_push p q r hp hq hr c e f g hs ht hu (encode_hartleyLoc (B : ℤ))
    rw [← H]
    exact le_trans (le_iSup (fun v => measureYoungRatio p q r c (f.push e) v) (g.push e))
      (le_iSup (fun u => ⨆ v, measureYoungRatio p q r c u v) (f.push e))
  · unfold measureYoungConstant
    apply iSup_le; intro f
    apply iSup_le; intro g
    have he := axisEmbed_injective d
    have H := measureYoungRatio_push p q r hp hq hr c (axisEmbed d) f g
      he.injOn he.injOn he.injOn (axisEmbed_loc d)
    rw [← H]
    exact le_trans (le_iSup (fun v => measureYoungRatio p q r c (f.push (axisEmbed d)) v) (g.push (axisEmbed d)))
      (le_iSup (fun u => ⨆ v, measureYoungRatio p q r c u v) (f.push (axisEmbed d)))

/-- The actual direct convolutions at h=1, on finite inputs, are the two
instances of the signed-pair operation used in the norm ratio. -/
theorem measureYoungRatio_H {d : ℕ} (p q r : ℝ≥0∞) (f g : SupportedInput (Lattice d)) :
    measureYoungRatio p q r hartleyCoeff f g =
      eLpNorm (convH 1 f.value g.value) r Measure.count /
        (eLpNorm f.value p Measure.count * eLpNorm g.value q Measure.count) := by
  unfold measureYoungRatio
  have H : convH 1 f.value g.value = signedPair f.support g.support id hartleyLoc hartleyCoeff f.value g.value := by
    funext z
    simpa using convH_supported_pair 1 f.support g.support f.value g.value f.vanishes g.vanishes z
  rw [H]

theorem measureYoungRatio_HF {d : ℕ} (p q r : ℝ≥0∞) (f g : SupportedInput (Lattice d)) :
    measureYoungRatio p q r mixedCoeff f g =
      eLpNorm (convHF 1 f.value g.value) r Measure.count /
        (eLpNorm f.value p Measure.count * eLpNorm g.value q Measure.count) := by
  unfold measureYoungRatio
  have H : convHF 1 f.value g.value = signedPair f.support g.support id hartleyLoc mixedCoeff f.value g.value := by
    funext z
    simpa using convHF_supported_pair 1 f.support g.support f.value g.value f.vanishes g.vanishes z
  rw [H]

/-- A supported function gives a genuine finitely supported sequence. -/
noncomputable def SupportedInput.toFinsupp {X : Type*} (f : SupportedInput X) : X →₀ ℂ :=
  Finsupp.onFinset f.support f.value (fun x hx => by
    classical
    by_contra hn
    exact hx (f.vanishes x hn))

/-- Conversely, a Finsupp is a supported input with its canonical support. -/
noncomputable def supportedOfFinsupp {X : Type*} (f : X →₀ ℂ) : SupportedInput X where
  support := f.support
  value := f
  vanishes := by
    intro x hx
    simpa [Finsupp.mem_support_iff] using hx

theorem supported_toFinsupp_apply {X : Type*} (f : SupportedInput X) (x : X) :
    f.toFinsupp x = f.value x := by
  classical
  simp [SupportedInput.toFinsupp]

/-- At h=1 the manuscript's weighted sequence norm is the counting norm. -/
theorem seqNorm_one_count {d : ℕ} (p : ℝ≥0∞) (f : Seq d) :
    seqNorm 1 p f = eLpNorm f p Measure.count := by
  simp [seqNorm, latticeMeasure]

/-- The concrete finite-support sharp constant agrees with the manuscript's
K at h=1, provided the chosen coefficient system has been identified with B.
The hypothesis is discharged separately by measureYoungRatio_H/HF. -/
theorem measureYoungConstant_eq_K {d : ℕ} (p q r : ℝ≥0∞) (c : Fin 4 → ℂ)
    (B : Targets.Product d)
    (hB : ∀ f g : SupportedInput (Lattice d), measureYoungRatio p q r c f g =
      eLpNorm (B 1 f.value g.value) r Measure.count /
        (eLpNorm f.value p Measure.count * eLpNorm g.value q Measure.count)) :
    measureYoungConstant (Lattice d) p q r c = Targets.K B 1 p q r := by
  classical
  apply le_antisymm
  · unfold measureYoungConstant
    apply iSup_le; intro f
    apply iSup_le; intro g
    have hf : (f.toFinsupp : Lattice d → ℂ) = f.value := by
      funext x; exact supported_toFinsupp_apply f x
    have hg : (g.toFinsupp : Lattice d → ℂ) = g.value := by
      funext x; exact supported_toFinsupp_apply g x
    by_cases hf0 : f.toFinsupp = 0
    · have hf' : f.value = 0 := by simpa [hf0] using hf.symm
      have hz : signedPair f.support g.support id hartleyLoc c f.value g.value = 0 := by
        funext z
        simp [signedPair, hf']
      unfold measureYoungRatio
      rw [hz, eLpNorm_zero, ENNReal.zero_div]
      exact zero_le _
    by_cases hg0 : g.toFinsupp = 0
    · have hg' : g.value = 0 := by simpa [hg0] using hg.symm
      have hz : signedPair f.support g.support id hartleyLoc c f.value g.value = 0 := by
        funext z
        simp [signedPair, hg']
      unfold measureYoungRatio
      rw [hz, eLpNorm_zero, ENNReal.zero_div]
      exact zero_le _
    rw [hB]
    let f' : {f : FinSeq d // f ≠ 0} := ⟨f.toFinsupp,hf0⟩
    let g' : {g : FinSeq d // g ≠ 0} := ⟨g.toFinsupp,hg0⟩
    unfold Targets.K
    have H := le_trans
      (le_iSup (fun v : {g : FinSeq d // g ≠ 0} =>
        seqNorm 1 r (B 1 f'.val v.val) /
          (seqNorm 1 p f'.val * seqNorm 1 q v.val)) g')
      (le_iSup (fun u : {f : FinSeq d // f ≠ 0} =>
        ⨆ v : {g : FinSeq d // g ≠ 0}, seqNorm 1 r (B 1 u.val v.val) /
          (seqNorm 1 p u.val * seqNorm 1 q v.val)) f')
    simpa only [f',g',seqNorm_one_count,hf,hg] using H
  · unfold Targets.K
    apply iSup_le; intro f
    apply iSup_le; intro g
    let u := supportedOfFinsupp f.val
    let v := supportedOfFinsupp g.val
    have H : measureYoungRatio p q r c u v =
        seqNorm 1 r (B 1 f.val g.val) /
          (seqNorm 1 p f.val * seqNorm 1 q g.val) := by
      simp only [hB,seqNorm_one_count,u,v,supportedOfFinsupp]
    rw [← H]
    unfold measureYoungConstant
    exact le_trans (le_iSup (fun v => measureYoungRatio p q r c u v) v)
      (le_iSup (fun u => ⨆ v, measureYoungRatio p q r c u v) u)

/-- Manuscript sharp finite-support constants for the two actual convolutions,
in every dimension, at h=1, with all nonzero extended exponents. -/
theorem K_H_dimension_one {d : ℕ} (p q r : ℝ≥0∞)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    Targets.K (@convH (d+1)) 1 p q r = Targets.K (@convH 1) 1 p q r := by
  rw [← measureYoungConstant_eq_K p q r hartleyCoeff (@convH (d+1)) (measureYoungRatio_H p q r),
      ← measureYoungConstant_eq_K p q r hartleyCoeff (@convH 1) (measureYoungRatio_H p q r)]
  exact (measureYoungConstant_dimension d p q r hp hq hr hartleyCoeff).trans
    (measureYoungConstant_dimension 0 p q r hp hq hr hartleyCoeff).symm

theorem K_HF_dimension_one {d : ℕ} (p q r : ℝ≥0∞)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    Targets.K (@convHF (d+1)) 1 p q r = Targets.K (@convHF 1) 1 p q r := by
  rw [← measureYoungConstant_eq_K p q r mixedCoeff (@convHF (d+1)) (measureYoungRatio_HF p q r),
      ← measureYoungConstant_eq_K p q r mixedCoeff (@convHF 1) (measureYoungRatio_HF p q r)]
  exact (measureYoungConstant_dimension d p q r hp hq hr mixedCoeff).trans
    (measureYoungConstant_dimension 0 p q r hp hq hr mixedCoeff).symm

end Hartley
