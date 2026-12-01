import Hartley.FourierAlgebra

open scoped BigOperators ENNReal
open MeasureTheory
namespace Hartley

/-- Counting-measure norm formula, with no real-valued truncation of infinity. -/
theorem count_norm_formula {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (f : X → ℂ) (p : ℝ≥0∞) (hp : p ≠ 0) (ht : p ≠ ⊤)
    (hf : AEStronglyMeasurable f Measure.count) :
    eLpNorm f p Measure.count = (∑' x, (‖f x‖ₑ : ℝ≥0∞) ^ p.toReal) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_eLpNorm' hp ht]
  unfold eLpNorm'
  rw [lintegral_count]

/-- Countable discrete functions are measurable, in particular all finite-support functions. -/
theorem count_aeStronglyMeasurable {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] (f : X → ℂ) :
    AEStronglyMeasurable f Measure.count := by
  exact (measurable_of_countable f).aestronglyMeasurable

/-- The extended L∞ norm really is the supremum of pointwise norms. -/
theorem count_norm_top {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] (f : X → ℂ) :
    eLpNorm f ⊤ Measure.count = ⨆ x, (‖f x‖ₑ : ℝ≥0∞) := by
  have hf := count_aeStronglyMeasurable f
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_count f

/-- Positive lattice weights preserve the essential supremum. -/
theorem lattice_norm_top {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) :
    seqNorm h ⊤ f = ⨆ n, (‖f n‖ₑ : ℝ≥0∞) := by
  have hw : ENNReal.ofReal (h ^ d) ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hh d))
  unfold seqNorm latticeMeasure
  rw [eLpNorm_smul_measure_of_ne_zero hw]
  simp [count_norm_top]

/-- Positive finite lattice weights give the exact p-moment formula. -/
theorem lattice_norm_finite {d : ℕ} (h : ℝ) (f : Seq d) (p : ℝ≥0∞)
    (hp : p ≠ 0) (ht : p ≠ ⊤) (hh : 0 < h) :
    seqNorm h p f = (ENNReal.ofReal (h ^ d)) ^ (1 / p.toReal) *
      (∑' n, (‖f n‖ₑ : ℝ≥0∞) ^ p.toReal) ^ (1 / p.toReal) := by
  have hw : ENNReal.ofReal (h ^ d) ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hh d))
  unfold seqNorm latticeMeasure
  rw [eLpNorm_smul_measure_of_ne_zero hw, count_norm_formula f p hp ht (count_aeStronglyMeasurable f)]
  simp [ENNReal.toReal_inv, smul_eq_mul, one_div]

/-- An actual finite-support counting norm, expressed as an extended-real moment. -/
theorem count_norm_supported {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] (s : Finset X) (f : X → ℂ) (p : ℝ≥0∞)
    (hp : p ≠ 0) (ht : p ≠ ⊤) (hs : ∀ x ∉ s, f x = 0) :
    eLpNorm f p Measure.count = (∑ x ∈ s, (‖f x‖ₑ : ℝ≥0∞) ^ p.toReal) ^ (1 / p.toReal) := by
  rw [count_norm_formula f p hp ht (count_aeStronglyMeasurable f)]
  congr 1
  apply tsum_eq_sum
  intro x hx
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp ht
  simp [hs x hx, ENNReal.zero_rpow_of_pos hpos]

/-- Injective finite encoding preserves the full extended-real counting norm
for all nonzero finite exponents. -/
theorem atomic_count_norm_finite {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [Countable X] [Countable Y]
    [DecidableEq Y] (s : Finset X) (e : X → Y) (f : X → ℂ) (p : ℝ≥0∞)
    (hp : p ≠ 0) (ht : p ≠ ⊤) (he : Set.InjOn e (↑s : Set X))
    (hs : ∀ x ∉ s, f x = 0) :
    eLpNorm (atomicPush s e f) p Measure.count = eLpNorm f p Measure.count := by
  classical
  rw [count_norm_supported (s.image e) (atomicPush s e f) p hp ht,
    count_norm_supported s f p hp ht hs]
  · congr 1
    rw [Finset.sum_image (fun x hx y hy h => he hx hy h)]
    apply Finset.sum_congr rfl
    intro x hx
    rw [atomicPush_at_injective s e f he x hx]
  · intro y hy
    exact atomicPush_off_image s e f y (fun x hx hxy => hy (Finset.mem_image.mpr ⟨x,hx,hxy⟩))

/-- Infinite-exponent preservation uses actual suprema, not p→∞ limits. -/
theorem atomic_count_norm_top {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [Countable X] [Countable Y]
    [DecidableEq Y] (s : Finset X) (e : X → Y) (f : X → ℂ)
    (he : Set.InjOn e (↑s : Set X)) (hs : ∀ x ∉ s, f x = 0) :
    eLpNorm (atomicPush s e f) ⊤ Measure.count = eLpNorm f ⊤ Measure.count := by
  classical
  rw [count_norm_top, count_norm_top]
  apply le_antisymm
  · apply iSup_le
    intro y
    by_cases hy : y ∈ s.image e
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      rw [atomicPush_at_injective s e f he x hx]
      exact le_iSup (fun x => (‖f x‖ₑ : ℝ≥0∞)) x
    · rw [atomicPush_off_image s e f y (fun x hx hxy => hy (Finset.mem_image.mpr ⟨x,hx,hxy⟩))]
      simp
  · apply iSup_le
    intro x
    by_cases hx : x ∈ s
    · rw [← atomicPush_at_injective s e f he x hx]
      exact le_iSup (fun y => (‖atomicPush s e f y‖ₑ : ℝ≥0∞)) (e x)
    · simp [hs x hx]

/-- One statement for all manuscript exponents, including infinity. -/
theorem atomic_count_norm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [Countable X] [Countable Y]
    [DecidableEq Y] (s : Finset X) (e : X → Y) (f : X → ℂ) (p : ℝ≥0∞)
    (hp : p ≠ 0) (he : Set.InjOn e (↑s : Set X)) (hs : ∀ x ∉ s, f x = 0) :
    eLpNorm (atomicPush s e f) p Measure.count = eLpNorm f p Measure.count := by
  by_cases ht : p = ⊤
  · subst p
    exact atomic_count_norm_top s e f he hs
  · exact atomic_count_norm_finite s e f p hp ht he hs

end Hartley
