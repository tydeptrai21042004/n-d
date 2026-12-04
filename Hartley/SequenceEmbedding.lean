import Hartley.EvenConvolution

open scoped ENNReal BigOperators
open MeasureTheory
namespace Hartley

/-- Every coordinate of a counting-space sequence is bounded by its p norm. -/
theorem counting_coordinate_le {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] (f : X → ℂ) (p : ℝ≥0∞) (hp : p ≠ 0) (x : X) :
    ‖f x‖ₑ ≤ eLpNorm f p Measure.count := by
  by_cases ht : p = ⊤
  · subst p
    rw [count_norm_top]
    exact le_iSup (fun x => ‖f x‖ₑ) x
  · rw [count_norm_formula f p hp ht (count_aeStronglyMeasurable f), one_div]
    apply (ENNReal.le_rpow_inv_iff (ENNReal.toReal_pos hp ht)).2
    exact ENNReal.le_tsum x

/-- On a counting space the p norm dominates the q norm for 0 < p ≤ q.
No density argument is used, so q = infinity is covered directly. -/
theorem counting_embedding {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] (f : X → ℂ) (p q : ℝ≥0∞) (hp : p ≠ 0) (hpq : p ≤ q) :
    eLpNorm f q Measure.count ≤ eLpNorm f p Measure.count := by
  by_cases hqt : q = ⊤
  · rw [hqt, count_norm_top]
    exact iSup_le (counting_coordinate_le f p hp)
  have hpt : p ≠ ⊤ := fun h => hqt (top_unique (h ▸ hpq))
  have hq : q ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hp) hpq)
  have hpR := ENNReal.toReal_pos hp hpt
  have hqR := ENNReal.toReal_pos hq hqt
  have hpqR := ENNReal.toReal_mono hqt hpq
  let A := eLpNorm f p Measure.count
  have hA : ∀ x, ‖f x‖ₑ ≤ A := counting_coordinate_le f p hp
  have hsum : (∑' x, ‖f x‖ₑ ^ p.toReal) = A ^ p.toReal := by
    unfold A
    rw [count_norm_formula f p hp hpt (count_aeStronglyMeasurable f), ← ENNReal.rpow_mul]
    have E : (1 / p.toReal) * p.toReal = 1 := by field_simp [hpR.ne']
    rw [E, ENNReal.rpow_one]
  rw [count_norm_formula f q hq hqt (count_aeStronglyMeasurable f), one_div]
  apply (ENNReal.rpow_inv_le_iff hqR).2
  have hd : 0 ≤ q.toReal - p.toReal := sub_nonneg.mpr hpqR
  calc
    (∑' x, ‖f x‖ₑ ^ q.toReal) ≤ ∑' x, ‖f x‖ₑ ^ p.toReal * A ^ (q.toReal-p.toReal) := by
      apply ENNReal.tsum_le_tsum
      intro x
      have E : q.toReal = p.toReal + (q.toReal-p.toReal) := by ring
      calc
        ‖f x‖ₑ ^ q.toReal = ‖f x‖ₑ ^ p.toReal * ‖f x‖ₑ ^ (q.toReal-p.toReal) := by
          nth_rw 1 [E]
          exact ENNReal.rpow_add_of_nonneg p.toReal (q.toReal - p.toReal) hpR.le hd
        _ ≤ _ := mul_le_mul_left' (ENNReal.rpow_le_rpow (hA x) hd) _
    _ = A ^ p.toReal * A ^ (q.toReal-p.toReal) := by rw [ENNReal.tsum_mul_right, hsum]
    _ = A ^ q.toReal := by
      rw [← ENNReal.rpow_add_of_nonneg p.toReal (q.toReal - p.toReal) hpR.le hd]
      have E : p.toReal + (q.toReal-p.toReal) = q.toReal := by ring
      rw [E]

/-- Membership in the weighted counting space implies membership at h=1. -/
theorem seqMem_one_of_weight {d : ℕ} (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞) (f : Seq d)
    (hf : SeqMem h p f) : SeqMem 1 p f := by
  have hw : ENNReal.ofReal (h^d) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hh d))
  have hw' : ENNReal.ofReal (h^d) ≠ ⊤ := ENNReal.ofReal_ne_top
  have H : (ENNReal.ofReal (h^d)) ^ Targets.reciprocal p ≠ 0 :=
    ne_of_gt (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hw) hw')
  have hnorm : seqNorm h p f < ⊤ := hf.2
  rw [seqNorm_weight h hh p] at hnorm
  have hfin : seqNorm 1 p f < ⊤ := by
    by_contra! htop
    have E : seqNorm 1 p f = ⊤ := top_unique htop
    rw [E, ENNReal.mul_top H] at hnorm
    exact (lt_irrefl _ hnorm)
  refine ⟨?_, hfin⟩
  simpa [latticeMeasure] using count_aeStronglyMeasurable f

/-- ℓ¹ domain bridge from the manuscript's actual weighted `MemLp` to the
summable Fourier coefficients used in the series proofs. -/
theorem seqMem_one_summable {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) : Summable (fun n => ‖f n‖) := by
  have H : seqNorm 1 1 f < ⊤ := (seqMem_one_of_weight h hh 1 f hf).2
  rw [seqNorm_one_count, eLpNorm_one_eq_lintegral_enorm] at H
  apply hasFiniteIntegral_count_iff.mp
  exact H

/-- Joint Hartley representation on the manuscript's weighted ℓ¹ domain. -/
theorem joint_operator_weighted_l1 {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) : jointHartley h f = fourier h (phi f) :=
  joint_operator_l1 h f (seqMem_one_summable h hh f hf)

/-- General weighted embedding inequality, with the natural ENNReal weight
factor; sharpness and equality characterization are separate obligations. -/
theorem lattice_embedding_bound {d : ℕ} (h : ℝ) (hh : 0 < h) (p q : ℝ≥0∞)
    (hp : p ≠ 0) (hpq : p ≤ q) (f : Seq d) :
    seqNorm h q f ≤ (ENNReal.ofReal (h^d)) ^ (Targets.reciprocal q - Targets.reciprocal p) * seqNorm h p f := by
  have hw : ENNReal.ofReal (h^d) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hh d))
  have ht : ENNReal.ofReal (h^d) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [seqNorm_weight h hh q, seqNorm_weight h hh p, ← mul_assoc,
    ← ENNReal.rpow_add _ _ hw ht, sub_add_cancel]
  apply mul_le_mul_left'
  rw [seqNorm_one_count, seqNorm_one_count]
  exact counting_embedding f p q hp hpq

/-- The even-kernel lemma on its actual weighted ℓ¹ × ℓᵖ domains. -/
theorem even_kernel_weighted {d : ℕ} (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞) (hp : p ≠ 0)
    (f g : Seq d) (hf : SeqMem h 1 f) (hg : SeqMem h p g) (he : reflect f = f) :
    convH h f g = convF h f g ∧ convHF h f g = convF h f g := by
  have hg1 : seqNorm 1 p g < ⊤ := (seqMem_one_of_weight h hh p g hg).2
  rw [seqNorm_one_count] at hg1
  let C := eLpNorm g p Measure.count
  have HC : ∀ n, ‖g n‖ₑ ≤ C := counting_coordinate_le g p hp
  have HB : ∀ n, ‖g n‖ ≤ C.toReal := by
    intro n
    have H := ENNReal.toReal_mono hg1.ne (HC n)
    simpa [enorm] using H
  exact even_convolution_l1_bounded h f g he (seqMem_one_summable h hh f hf) C.toReal HB

end Hartley
