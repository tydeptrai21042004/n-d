import Hartley.Extensions.FiniteSharpUpper
import Hartley.FrequencyMeasure

open MeasureTheory
open scoped BigOperators ENNReal
namespace Hartley

/-- The actual normalized finite-grid measure, for all extended exponents. -/
theorem finite_probability_norm_candidate {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] (p : ℝ≥0∞) (f : X → ℂ) :
    eLpNorm f p ((Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count) =
      ((Fintype.card X : ℝ≥0∞)⁻¹)^Targets.reciprocal p * eLpNorm f p Measure.count := by
  have H : ((Fintype.card X : ℝ≥0∞)⁻¹) ≠ 0 := by simp
  rw [eLpNorm_smul_measure_of_ne_zero H]
  simp [Targets.reciprocal,one_div,smul_eq_mul]

/-- For a symmetric kernel the inverse formula is the same matrix divided by L. -/
theorem finite_inverse_scaled_forward_candidate {X : Type*} [Fintype X]
    (A : X → X → ℝ) (hs : ∀ i j, A i j = A j i) (f : X → ℂ) :
    finiteInverse A f = fun n => (Fintype.card X : ℂ)⁻¹ * finiteTransform A f n := by
  funext n
  unfold finiteInverse finiteTransform
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [hs n k]

/-- Reciprocal exponents cancel the inverse normalization exactly.  No
finite-dimensional duality theorem or sharp estimate is assumed. -/
theorem finite_inverse_ratio_cancel_candidate (w : ℝ≥0∞) (hw : w ≠ 0)
    (ht : w ≠ ⊤) (u v : ℝ) (hu : 0 ≤ u) (he : u+v=1) (A B : ℝ≥0∞) :
    (w*A)/(w^u*B) = (w^v*A)/B := by
  have hpow : w = w^u*w^v := by
    rw [← ENNReal.rpow_add _ _ hw ht,he,ENNReal.rpow_one]
  have h0 : w^u ≠ 0 := ne_of_gt (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hw) ht)
  have htop : w^u ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hu ht
  calc
    _ = (w^u*(w^v*A))/(w^u*B) := by rw [← mul_assoc,← hpow]
    _ = _ := ENNReal.mul_div_mul_left _ _ h0 htop

/-- Equality of the actual extended-real forward and inverse norm ratios,
including p=1, q=infinity. This proves the normalization step independently
of the unknown interior sharp forward constant. -/
theorem finite_inverse_ratio_candidate {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] (A : X → X → ℝ) (hs : ∀ i j, A i j = A j i)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (f : X → ℂ) :
    eLpNorm (finiteInverse A f) (Targets.conjExp p) Measure.count /
      eLpNorm f p ((Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count) =
    eLpNorm (finiteTransform A f) (Targets.conjExp p)
      ((Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count) / eLpNorm f p Measure.count := by
  let w : ℝ≥0∞ := (Fintype.card X : ℝ≥0∞)⁻¹
  have hw : w ≠ 0 := by simp [w]
  have ht : w ≠ ⊤ := by simp [w,Fintype.card_ne_zero]
  have hz : ‖(Fintype.card X : ℂ)⁻¹‖ₑ = w := by
    rw [← ofReal_norm_eq_enorm,norm_inv,Complex.norm_natCast]
    simp [w,ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos : (0:ℝ)<Fintype.card X)]
  rw [finite_inverse_scaled_forward_candidate A hs,
    finite_probability_norm_candidate p f,
    finite_probability_norm_candidate (Targets.conjExp p) (finiteTransform A f)]
  have E : eLpNorm (fun n => (Fintype.card X : ℂ)⁻¹ * finiteTransform A f n)
      (Targets.conjExp p) Measure.count = w * eLpNorm (finiteTransform A f) (Targets.conjExp p) Measure.count := by
    simpa [Pi.smul_apply,smul_eq_mul,hz] using
      (eLpNorm_const_smul (Fintype.card X : ℂ)⁻¹ (finiteTransform A f) (Targets.conjExp p) Measure.count)
  rw [E]
  exact finite_inverse_ratio_cancel_candidate w hw ht _ _ ENNReal.toReal_nonneg
    (reciprocal_conjugate_sum p hp) _ _

/-- The manuscript's inverse norm, absent from the original FiniteSharp target. -/
noncomputable def Targets.finiteInverseC {X : Type*} [Fintype X] [MeasurableSpace X]
    (A : X → X → ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ f : {f : X → ℂ // f ≠ 0},
    eLpNorm (finiteInverse A f.val) (Targets.conjExp p) Measure.count /
      eLpNorm f.val p ((Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count)

theorem finite_inverseC_eq_forward_candidate {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] (A : X → X → ℝ) (hs : ∀ i j, A i j = A j i)
    (p : ℝ≥0∞) (hp : 1 ≤ p) : Targets.finiteInverseC A p = Targets.finiteC A p := by
  unfold Targets.finiteInverseC Targets.finiteC
  congr 1
  funext f
  exact finite_inverse_ratio_candidate A hs p hp f.val

/-- Both actual Hartley matrices have identical forward and inverse constants
for every manuscript exponent, without the divisibility restriction. -/
theorem finite_grid_inverseC_eq_candidate (m d : ℕ) [NeZero m]
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    letI : MeasurableSpace (Grid m d) := ⊤
    Targets.finiteInverseC (finiteJointKernel (m := m) (d := d)) p = Targets.finiteC (finiteJointKernel (m := m) (d := d)) p ∧
    Targets.finiteInverseC (finiteSepKernel (m := m) (d := d)) p = Targets.finiteC (finiteSepKernel (m := m) (d := d)) p := by
  letI : MeasurableSpace (Grid m d) := ⊤
  haveI : Nonempty (Grid m d) := ⟨0⟩
  exact ⟨finite_inverseC_eq_forward_candidate _ finiteJoint_symmetric_candidate p hp,
    finite_inverseC_eq_forward_candidate _ finiteSep_symmetric_candidate p hp⟩

/-- Bridge real finite moments to the actual counting norm. -/
theorem finite_count_real_candidate {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (f : X → ℂ) (p : ℝ≥0∞) (hp : p ≠ 0) (ht : p ≠ ⊤) :
    eLpNorm f p Measure.count = ENNReal.ofReal ((∑ i, ‖f i‖^p.toReal)^(1/p.toReal)) := by
  rw [count_norm_supported Finset.univ f p hp ht (by simp),
    ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
    ofReal_sum_nonnegative _ _ (fun i => Real.rpow_nonneg (norm_nonneg _) _)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg,ofReal_norm_eq_enorm]

/-- The probability norm bridge, for nonzero finite exponents. -/
theorem finite_probability_real_candidate {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (f : X → ℂ) (p : ℝ≥0∞)
    (hp : p ≠ 0) (ht : p ≠ ⊤) :
    eLpNorm f p ((Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count) =
      ENNReal.ofReal ((cyclicMoment p.toReal f)^(1/p.toReal)) := by
  have hcard : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum : 0 ≤ ∑ i, ‖f i‖^p.toReal := Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hw : ((Fintype.card X : ℝ≥0∞)⁻¹) = ENNReal.ofReal ((Fintype.card X : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hcard]; simp
  rw [finite_probability_norm_candidate p f,finite_count_real_candidate f p hp ht,hw]
  unfold cyclicMoment Targets.reciprocal
  simp only [ENNReal.toReal_inv,one_div]
  have hwi : 0 ≤ (Fintype.card X : ℝ)⁻¹ := inv_nonneg.mpr hcard.le
  have hr : 0 ≤ p.toReal⁻¹ := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hwi hr,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hwi _), ← Real.mul_rpow hwi hsum]

/-- The actual finite norm at p=1 is the sum of coefficient moduli. -/
theorem finite_count_one_candidate {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (f : X → ℂ) :
    eLpNorm f 1 Measure.count = ENNReal.ofReal (∑ i, ‖f i‖) := by
  rw [finite_count_real_candidate f 1 one_ne_zero (by simp)]
  simp

/-- A general sharp p=1 certificate from a kernel maximum, using the original
supremum definition rather than a surrogate real moment. -/
theorem finiteC_one_of_max_candidate {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (A : X → X → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hA : ∀ i j, |A i j| ≤ M)
    (hw : ∃ f : X → ℂ, ∃ k, (∑ i, ‖f i‖)=1 ∧ ‖finiteTransform A f k‖=M) :
    Targets.finiteC A 1 = ENNReal.ofReal M := by
  classical
  unfold Targets.finiteC
  simp only [show Targets.conjExp 1 = ⊤ by simp [Targets.conjExp]]
  apply le_antisymm
  · apply iSup_le
    intro f
    rw [← finiteSupNorm_probability_candidate,finite_count_one_candidate]
    have hS : 0 < ∑ i, ‖f.val i‖ := by
      obtain ⟨i,hi⟩ : ∃ i, f.val i ≠ 0 := by
        by_contra! H; exact f.property (funext H)
      exact (norm_pos_iff.mpr hi).trans_le (Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i))
    apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hS).ne' ENNReal.ofReal_ne_top).2
    rw [← ENNReal.ofReal_mul hM]
    exact (finiteSupNorm_le_candidate _ _ (by positivity)).2 (finite_HY_one_candidate A M hA f.val)
  · obtain ⟨f,k,hf,hk⟩ := hw
    have hn : f ≠ 0 := by intro E; simp [E] at hf
    have H := le_iSup (fun u : {f : X → ℂ // f ≠ 0} =>
      eLpNorm (finiteTransform A u.val) ⊤ ((Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count) /
        eLpNorm u.val 1 Measure.count) ⟨f,hn⟩
    rw [← finiteSupNorm_probability_candidate,finite_count_one_candidate,hf,ENNReal.ofReal_one,div_one] at H
    have L : ENNReal.ofReal M ≤ finiteSupNorm (finiteTransform A f) := by
      rw [← hk]
      exact le_iSup (fun j => ENNReal.ofReal ‖finiteTransform A f j‖) k
    exact L.trans H

/-- Exact sharp p=1 constants on the original finiteC, at all positive
multiples of eight and positive dimensions. -/
theorem finiteC_one_grid_candidate (l d : ℕ) [NeZero (8*l)] (hl : 0 < l) :
    letI : MeasurableSpace (Grid (8*l) (d+1)) := ⊤
    Targets.finiteC (finiteJointKernel (m := 8*l) (d := d+1)) 1 = ENNReal.ofReal (Real.sqrt 2) ∧
    Targets.finiteC (finiteSepKernel (m := 8*l) (d := d+1)) 1 = ENNReal.ofReal ((Real.sqrt 2)^(d+1)) := by
  letI : MeasurableSpace (Grid (8*l) (d+1)) := ⊤
  haveI : Nonempty (Grid (8*l) (d+1)) := ⟨0⟩
  letI : MeasurableSingletonClass (Grid (8*l) (d+1)) := ⟨fun _ => by trivial⟩
  obtain ⟨H,S⟩ := finite_HY_one_grid_witnesses_candidate l d hl
  exact ⟨finiteC_one_of_max_candidate _ _ (by positivity) finiteJoint_abs_bound H,
    finiteC_one_of_max_candidate _ _ (by positivity) finiteSep_abs_bound S⟩

section GenericGramDecidability

attribute [local instance] Classical.propDecidable

/-- Parseval proves the original finiteC at p=2, for every nonempty grid. -/
theorem finiteC_two_of_gram_candidate {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (A : X → X → ℝ)
    (hG : ∀ i j, (∑ k, (A i k:ℂ)*(A j k:ℂ)) = if i=j then (Fintype.card X:ℂ) else 0) :
    Targets.finiteC A 2 = 1 := by
  classical
  unfold Targets.finiteC
  simp only [show Targets.conjExp 2 = 2 by norm_num [Targets.conjExp]]
  have H (f : {f : X → ℂ // f ≠ 0}) :
      eLpNorm (finiteTransform A f.val) 2 ((Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count) /
        eLpNorm f.val 2 Measure.count = 1 := by
    have E := finite_parseval_of_gram_candidate A hG f.val
    have hE : cyclicMoment 2 (finiteTransform A f.val) = ∑ i, ‖f.val i‖^2 := by
      simpa [cyclicMoment,Real.rpow_two] using E
    rw [finite_probability_real_candidate _ 2 (by norm_num) (by norm_num),
      finite_count_real_candidate _ 2 (by norm_num) (by norm_num)]
    norm_num only [ENNReal.toReal_ofNat,Real.rpow_two]
    rw [hE]
    have hS : 0 < ∑ i, ‖f.val i‖^2 := by
      obtain ⟨i,hi⟩ : ∃ i, f.val i ≠ 0 := by
        by_contra! Z; exact f.property (funext Z)
      exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
        (Finset.single_le_sum (f := fun j : X => ‖f.val j‖ ^ (2 : ℕ))
          (fun j _ => sq_nonneg ‖f.val j‖) (Finset.mem_univ i))
    exact ENNReal.div_self (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hS _)).ne' ENNReal.ofReal_ne_top
  let v : X → ℂ := fun _ => 1
  have hv : v ≠ 0 := by
    intro E
    have J := congrFun E (Classical.choice (inferInstance : Nonempty X))
    simp [v] at J
  apply le_antisymm
  · exact iSup_le (fun f => (H f).le)
  · let w : {w : X → ℂ // w ≠ 0} := ⟨v, hv⟩
    calc
      1 = eLpNorm (finiteTransform A w.val) 2 ((Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count) /
          eLpNorm w.val 2 Measure.count := (H w).symm
      _ ≤ _ := le_iSup (fun u : {u : X → ℂ // u ≠ 0} =>
        eLpNorm (finiteTransform A u.val) 2 ((Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count) /
          eLpNorm u.val 2 Measure.count) w

end GenericGramDecidability

theorem finiteC_two_grid_candidate (m d : ℕ) [NeZero m] :
    letI : MeasurableSpace (Grid m d) := ⊤
    Targets.finiteC (finiteJointKernel (m := m) (d := d)) 2 = 1 ∧
    Targets.finiteC (finiteSepKernel (m := m) (d := d)) 2 = 1 := by
  letI : MeasurableSpace (Grid m d) := ⊤
  haveI : Nonempty (Grid m d) := ⟨0⟩
  letI : MeasurableSingletonClass (Grid m d) := ⟨fun _ => by trivial⟩
  constructor <;> apply finiteC_two_of_gram_candidate
  · intro i j; by_cases h : i = j <;> simpa [Fintype.card_pi, ZMod.card, h] using cyclic_joint_gram_candidate i j
  · intro i j; by_cases h : i = j <;> simpa [Fintype.card_pi, ZMod.card, h] using cyclic_sep_gram_candidate i j

end Hartley
