import Hartley.FourierInterpolation

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace Hartley

/-- Reflection bound agrees with the manuscript beta on its HY range. -/
theorem reflection_beta_candidate (p : ℝ≥0∞) (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    reflectionBound p = ENNReal.ofReal (Targets.beta p) := by
  have H := reciprocal_antitone_candidate (ne_of_gt (zero_lt_one.trans_le hp)) hp2
  have H' : (1/2 : ℝ) ≤ Targets.reciprocal p := by
    simpa [Targets.reciprocal] using H
  rw [reflectionBound_real_candidate, abs_of_nonneg (sub_nonneg.mpr H'), Targets.beta]

theorem kappa_one_candidate : Targets.kappaIntegral 1 = ENNReal.ofReal (Real.sqrt 2) := by
  simp [Targets.kappaIntegral]

theorem kappa_two_candidate : Targets.kappaIntegral 2 = 1 := by
  have M : cosineMoment 0 1 = 1/2 := by
    rw [← cosineMoment_shift_candidate (Real.pi/4) 1, cosineMoment_one_candidate]
  unfold Targets.kappaIntegral
  rw [if_neg (by norm_num : (2 : ℝ≥0∞) ≠ 1), show Targets.conjExp 2 = 2 by norm_num [Targets.conjExp]]
  norm_num only [ENNReal.toReal_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0), M]
  rw [← Real.sqrt_eq_rpow]
  have E : Real.sqrt 2 * Real.sqrt (1/2) = 1 := by
    rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  rw [E, ENNReal.ofReal_one]

theorem beta_one_candidate : ENNReal.ofReal (Targets.beta 1) = ENNReal.ofReal (Real.sqrt 2) := by
  unfold Targets.beta Targets.reciprocal
  norm_num [Real.sqrt_eq_rpow]

theorem beta_two_candidate : ENNReal.ofReal (Targets.beta 2) = 1 := by
  norm_num [Targets.beta, Targets.reciprocal, ENNReal.toReal_inv]

theorem kappa_bounds_all_candidate (p : ℝ≥0∞) (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    1 ≤ Targets.kappaIntegral p ∧ Targets.kappaIntegral p ≤ Targets.C (@jointHartley 1) 1 p := by
  rcases eq_or_lt_of_le hp with h | h
  · subst p
    rw [kappa_one_candidate, C_joint_one_unit 0]
    have H : (1 : ℝ) ≤ Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)), Real.sqrt_nonneg 2]
    exact ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal H, le_rfl⟩
  rcases eq_or_lt_of_le hp2 with he | hi
  · subst p
    rw [kappa_two_candidate, (C_two_all_candidate 1 1 (by norm_num) (by norm_num)).2.1]
    exact ⟨le_rfl, le_rfl⟩
  exact ⟨(strict_kappa_candidate p h hi).1.le, (strict_kappa_candidate p h hi).2.le⟩

theorem hartley_constant_finite_candidate (p : ℝ≥0∞) (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    Targets.C (@jointHartley 1) 1 p ≠ ⊤ := by
  have U := (hartley_upper_from_fourier_candidate 1 1 (by norm_num) p hp
    (fourierHY_finite_constant_candidate 1 1 p (by norm_num) (by norm_num) hp hp2).le).1
  exact ne_of_lt (U.trans_lt (lt_top_iff_ne_top.mpr (reflectionBound_finite_candidate p)))

theorem hartley_constant_nonzero_candidate (p : ℝ≥0∞) (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    Targets.C (@jointHartley 1) 1 p ≠ 0 :=
  ne_of_gt (zero_lt_one.trans_le ((kappa_bounds_all_candidate p hp hp2).1.trans (kappa_bounds_all_candidate p hp hp2).2))

/-- Both chains in thm:HY-Hd, plus its exact endpoint clauses. The cosine
integral defines kappa; the separate Gamma evaluation is not used. -/
def Targets.JointHYAll : Prop :=
  (∀ (d : ℕ) (h : ℝ) (p : ℝ≥0∞), 0 < d → 0 < h → 1 ≤ p → p ≤ 2 →
    1 ≤ kappaIntegral p ∧ kappaIntegral p ≤ C (@jointHartley 1) 1 p ∧
    C (@jointHartley 1) 1 p = C (@jointHartley d) h p ∧
    C (@jointHartley d) h p = C (@jointHartley (d+1)) h p ∧
    C (@jointHartley (d+1)) h p ≤ ENNReal.ofReal (beta p) ∧
    (kappaIntegral p)^d ≤ (C (@jointHartley 1) 1 p)^d ∧
    (C (@jointHartley 1) 1 p)^d ≤ C (@sepHartley d) h p ∧
    C (@sepHartley d) h p ≤ (ENNReal.ofReal (beta p))^d) ∧
  C (@jointHartley 1) 1 1 = ENNReal.ofReal (Real.sqrt 2) ∧
  kappaIntegral 1 = ENNReal.ofReal (Real.sqrt 2) ∧
  ENNReal.ofReal (beta 1) = ENNReal.ofReal (Real.sqrt 2) ∧
  C (@jointHartley 1) 1 2 = 1 ∧ kappaIntegral 2 = 1 ∧ ENNReal.ofReal (beta 2) = 1

theorem jointHYAll_candidate : Targets.JointHYAll := by
  refine ⟨?_, C_joint_one_unit 0, kappa_one_candidate, beta_one_candidate,
    (C_two_all_candidate 1 1 (by norm_num) (by norm_num)).2.1, kappa_two_candidate, beta_two_candidate⟩
  intro d h p hd hh hp hp2
  obtain ⟨h1,h2⟩ := kappa_bounds_all_candidate p hp hp2
  have J := joint_dimension_all_candidate d h p hd hh hp hp2
  have J' := joint_dimension_all_candidate (d+1) h p (by omega) hh hp hp2
  have T := exact_tensorization_candidate d h p hd hh hp hp2
  have U := hartley_upper_from_fourier_candidate (d+1) h hh p hp
    (fourierHY_finite_constant_candidate (d+1) h p (by omega) hh hp hp2).le
  have V := hartley_upper_from_fourier_candidate d h hh p hp
    (fourierHY_finite_constant_candidate d h p hd hh hp hp2).le
  rw [reflection_beta_candidate p hp hp2] at U V
  exact ⟨h1,h2,J.symm,J.trans J'.symm,U.1,pow_le_pow_left' h2 d,T.ge,V.2⟩

theorem dimension_ratio_all_candidate (d : ℕ) (h : ℝ) (p : ℝ≥0∞)
    (hd : 0 < d) (hh : 0 < h) (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    Targets.C (@sepHartley d) h p / Targets.C (@jointHartley d) h p =
      (Targets.C (@jointHartley 1) 1 p)^(d-1) :=
  dimension_ratio_candidate d h p hd hh hp hp2 (hartley_constant_nonzero_candidate p hp hp2)
    (hartley_constant_finite_candidate p hp hp2)

theorem kappa_strict_below_two_candidate (p : ℝ≥0∞) (hp : 1 ≤ p) (hp2 : p < 2) :
    1 < Targets.kappaIntegral p := by
  rcases eq_or_lt_of_le hp with he | hi
  · subst p
    rw [kappa_one_candidate]
    have H : 1 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)),Real.sqrt_nonneg 2]
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < Real.sqrt 2)).2 H
  · exact (strict_kappa_candidate p hi hp2).1

example : Targets.JointHYAll := jointHYAll_candidate
end Hartley
