import Hartley.MeasureYoung

open scoped ENNReal BigOperators
open MeasureTheory
namespace Hartley

/-- Positive lattice measure scaling, also at exponent infinity. -/
theorem seqNorm_weight {d : ℕ} (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞) (f : Seq d) :
    seqNorm h p f = (ENNReal.ofReal (h^d)) ^ (Targets.reciprocal p) * seqNorm 1 p f := by
  have hw : ENNReal.ofReal (h^d) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hh d))
  rw [seqNorm_one_count]
  unfold seqNorm latticeMeasure Targets.reciprocal
  rw [eLpNorm_smul_measure_of_ne_zero hw]
  simp [one_div, smul_eq_mul]

/-- Scalar homogeneity on the actual weighted measure. -/
theorem seqNorm_scalar {d : ℕ} (h : ℝ) (p : ℝ≥0∞) (z : ℂ) (f : Seq d) :
    seqNorm h p (fun n => z * f n) = ‖z‖ₑ * seqNorm h p f := by
  unfold seqNorm
  simpa [Pi.smul_apply, smul_eq_mul] using eLpNorm_const_smul z f p (latticeMeasure d h)

theorem convF_scale {d : ℕ} (h : ℝ) (f g : Seq d) :
    convF h f g = fun n => (h : ℂ)^d * convF 1 f g n := by
  funext n
  simp [convF]

theorem convH_scale {d : ℕ} (h : ℝ) (f g : Seq d) :
    convH h f g = fun n => (h : ℂ)^d * convH 1 f g n := by
  funext n
  simp only [convH, Complex.ofReal_one, one_pow]
  ring

theorem convHF_scale {d : ℕ} (h : ℝ) (f g : Seq d) :
    convHF h f g = fun n => (h : ℂ)^d * convHF 1 f g n := by
  funext n
  simp only [convHF, Complex.ofReal_one, one_pow]
  ring

/-- The extended-exponent Young relation implies the real reciprocal relation,
including when one or more exponents are infinite. -/
theorem young_reciprocal_relation (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r) :
    Targets.reciprocal p + Targets.reciprocal q = 1 + Targets.reciprocal r := by
  obtain ⟨hp,hq,hr,he⟩ := ha
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hq)
  have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hr)
  have hp' : p⁻¹ ≠ ⊤ := by simpa using hp0
  have hq' : q⁻¹ ≠ ⊤ := by simpa using hq0
  have hr' : r⁻¹ ≠ ⊤ := by simpa using hr0
  have H := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add hp' hq', ENNReal.toReal_add ENNReal.one_ne_top hr'] at H
  simpa [Targets.reciprocal] using H

/-- A common nonzero finite scaling factor cancels even in extended norm ratios. -/
theorem young_weight_cancel (w : ℝ≥0∞) (hw : w ≠ 0) (ht : w ≠ ⊤)
    (u v z : ℝ) (hz : 0 ≤ z) (he : u + v = 1 + z) (A B C : ℝ≥0∞) :
    (w ^ z * (w * A)) / ((w ^ u * B) * (w ^ v * C)) = A / (B*C) := by
  have hpow : w ^ u * w ^ v = w ^ z * w := by
    calc
      w ^ u * w ^ v = w ^ (u+v) := (ENNReal.rpow_add u v hw ht).symm
      _ = w ^ (z+1) := by rw [he, add_comm (1 : ℝ) z]
      _ = w ^ z * w := by rw [ENNReal.rpow_add z 1 hw ht, ENNReal.rpow_one]
  have h0 : w ^ z * w ≠ 0 := by
    exact mul_ne_zero (ne_of_gt (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hw) ht)) hw
  have htop : w ^ z * w ≠ ⊤ := by
    exact ne_of_lt (ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg hz ht) ht)
  calc
    _ = (w ^ z * w * A) / ((w ^ u * w ^ v) * (B*C)) := by congr 1 <;> ac_rfl
    _ = A / (B*C) := by rw [hpow, ENNReal.mul_div_mul_left _ _ h0 htop]

/-- Generic scaling for the manuscript's finite-support sharp constant.
The scaling hypothesis is discharged by the actual convolution formulas above. -/
theorem K_weight_invariant {d : ℕ} (B : Targets.Product d)
    (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r)
    (hB : ∀ f g, B h f g = fun n => (h : ℂ)^d * B 1 f g n) :
    Targets.K B h p q r = Targets.K B 1 p q r := by
  have hw : ENNReal.ofReal (h^d) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hh d))
  have hn : ‖(h : ℂ)^d‖ₑ = ENNReal.ofReal (h^d) := by
    rw [← ofReal_norm_eq_enorm, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  unfold Targets.K
  congr 1
  funext f
  congr 1
  funext g
  rw [seqNorm_weight h hh r, hB, seqNorm_scalar, hn,
    seqNorm_weight h hh p, seqNorm_weight h hh q]
  exact young_weight_cancel _ hw ENNReal.ofReal_ne_top _ _ _ ENNReal.toReal_nonneg (young_reciprocal_relation p q r ha) _ _ _

/-- Finite-support sharp dimension invariance for every positive lattice spacing. -/
theorem K_H_dimension_weighted (d : ℕ) (h : ℝ) (hh : 0 < h)
    (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r) :
    Targets.K (@convH (d+1)) h p q r = Targets.K (@convH 1) h p q r := by
  rw [K_weight_invariant (@convH (d+1)) h hh p q r ha (convH_scale h),
    K_weight_invariant (@convH 1) h hh p q r ha (convH_scale h)]
  exact K_H_dimension_one p q r (ne_of_gt (lt_of_lt_of_le zero_lt_one ha.1))
    (ne_of_gt (lt_of_lt_of_le zero_lt_one ha.2.1))
    (ne_of_gt (lt_of_lt_of_le zero_lt_one ha.2.2.1))

theorem K_HF_dimension_weighted (d : ℕ) (h : ℝ) (hh : 0 < h)
    (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r) :
    Targets.K (@convHF (d+1)) h p q r = Targets.K (@convHF 1) h p q r := by
  rw [K_weight_invariant (@convHF (d+1)) h hh p q r ha (convHF_scale h),
    K_weight_invariant (@convHF 1) h hh p q r ha (convHF_scale h)]
  exact K_HF_dimension_one p q r (ne_of_gt (lt_of_lt_of_le zero_lt_one ha.1))
    (ne_of_gt (lt_of_lt_of_le zero_lt_one ha.2.1))
    (ne_of_gt (lt_of_lt_of_le zero_lt_one ha.2.2.1))

end Hartley
