import Hartley.ReflectionYoung

open scoped ENNReal BigOperators
namespace Hartley

/-- Reciprocal order reversal on the manuscript exponent domain, including ∞. -/
theorem reciprocal_antitone_candidate {p q : ℝ≥0∞} (hp : p ≠ 0) (hpq : p ≤ q) :
    Targets.reciprocal q ≤ Targets.reciprocal p := by
  unfold Targets.reciprocal
  exact ENNReal.toReal_mono (by simpa using hp) (ENNReal.inv_le_inv.mpr hpq)

theorem young_theta_region_candidate (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r)
    (hp : p ≤ 2) (hq : q ≤ 2) (hr : 2 ≤ r) :
    Targets.theta p q r = 1/2 ∧
    |Targets.reciprocal q-1/2|+|Targets.reciprocal r-1/2| = 1-Targets.reciprocal p := by
  have P := reciprocal_antitone_candidate (ne_of_gt (zero_lt_one.trans_le ha.1)) hp
  have Q := reciprocal_antitone_candidate (ne_of_gt (zero_lt_one.trans_le ha.2.1)) hq
  have R := reciprocal_antitone_candidate (by norm_num : (2:ℝ≥0∞) ≠ 0) hr
  have E : Targets.reciprocal 2 = 1/2 := by norm_num [Targets.reciprocal]
  rw [E] at P Q R
  have rel := young_reciprocal_relation p q r ha
  unfold Targets.theta
  rw [abs_of_nonneg (sub_nonneg.mpr P),abs_of_nonneg (sub_nonneg.mpr Q),abs_of_nonpos (sub_nonpos.mpr R)]
  constructor <;> linarith

/-- The precise HY-type upper bounds follow from transport and exponent
arithmetic. No Fourier Hausdorff–Young interpolation is required. -/
theorem hy_convolution_pointwise_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r)
    (hp : p ≤ 2) (hq : q ≤ 2) (hr : 2 ≤ r)
    (f g : Seq d) (hf : SeqMem h p f) (hg : SeqMem h q g) :
    seqNorm h r (convHF h f g) ≤ ENNReal.ofReal (Real.rpow 2 (1-Targets.reciprocal p))*(seqNorm h p f*seqNorm h q g) ∧
    seqNorm h r (convH h f g) ≤ ENNReal.ofReal (Real.sqrt 2)*(seqNorm h p f*seqNorm h q g) := by
  obtain ⟨T,M⟩ := young_theta_region_candidate p q r ha hp hq hr
  obtain ⟨H,F,_⟩ := reflection_young_bound_candidate h hh p q r ha f g hf hg
  rw [reflection_product_candidate,T] at H
  have hroot : Real.rpow 2 (1/2 : ℝ) = Real.sqrt 2 := by
    change (2 : ℝ) ^ (1/2 : ℝ) = Real.sqrt 2
    exact (Real.sqrt_eq_rpow (2 : ℝ)).symm
  rw [hroot] at H
  rw [reflection_mixed_product_candidate,M] at F
  exact ⟨F,H⟩

theorem hyConvolution_candidate : Targets.HYConvolution := by
  intro d h p q r hd hh ha hp hq hr
  exact ⟨KFull_le_of_bound _ h hh p q r ha _ (fun f g hf hg => (hy_convolution_pointwise_candidate h hh p q r ha hp hq hr f g hf hg).1),
    KFull_le_of_bound _ h hh p q r ha _ (fun f g hf hg => (hy_convolution_pointwise_candidate h hh p q r ha hp hq hr f g hf hg).2)⟩

/-- The r≥2 portion of the interpolated Young estimate, including its
boundary at r=2. The r<2 interpolation is still a separate obligation. -/
theorem interpolated_young_large_r_candidate (d : ℕ) (h : ℝ) (hh : 0 < h)
    (hd : 0 < d) (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r)
    (hp : p ≤ 2) (hq : q ≤ 2) (hr : 2 ≤ r) :
    Targets.KFull (@convH d) h p q r ≤ ENNReal.ofReal (if r ≤ 2 then Real.rpow 2 (Targets.reciprocal r) else Real.sqrt 2) := by
  have H := (hyConvolution_candidate d h p q r hd hh ha hp hq hr).2
  split_ifs with E
  · have E' : r = 2 := le_antisymm E hr
    subst r
    simpa [Targets.reciprocal,Real.sqrt_eq_rpow] using H
  · exact H

example : Targets.HYConvolution := hyConvolution_candidate

end Hartley
