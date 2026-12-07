import Hartley.PointMassDilation

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace Hartley

/-- The point at zero has constant kernel one, hence unit ratio. -/
theorem hartley_zero_unit_ratio_candidate (p : ℝ≥0∞) (hp : 1 < p) (hp2 : p < 2) :
    freqNorm 1 (Targets.conjExp p) (jointHartley 1 (Finsupp.single (0 : Lattice 1) 1)) /
      seqNorm 1 p (Finsupp.single (0 : Lattice 1) 1) = 1 := by
  obtain ⟨hq,ht,_,_,_⟩ := interior_conjugate_candidate p hp hp2
  let q := Targets.conjExp p
  have E : jointHartley 1 (Finsupp.single (0 : Lattice 1) 1) = (fun _ => (1:ℂ)) := by
    funext y; rw [joint_unit_transform]; simp [phase,cas]
  letI : IsFiniteMeasure (freqMeasure 1 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  rw [unit_point_norm p (ne_of_gt (zero_lt_one.trans hp)),div_one,E,freqNorm,
    bounded_eLpNorm_formula _ continuous_const 1 zero_le_one (fun _ => by simp) q
      (ne_of_gt ((zero_le (2 : ℝ≥0∞)).trans_lt hq)) ht]
  simp [Measure.real,freqMeasure_mass_one,Real.one_rpow]

/-- Scalar homogeneity cancels in the ratio of a nonzero point mass. -/
theorem hartley_point_scalar_ratio_candidate (p : ℝ≥0∞) (hp : 1 ≤ p) (m : Lattice 1)
    (z : ℂ) (hz : z ≠ 0) :
    freqNorm 1 (Targets.conjExp p) (jointHartley 1 (Finsupp.single m z)) / seqNorm 1 p (Finsupp.single m z) =
    freqNorm 1 (Targets.conjExp p) (jointHartley 1 (Finsupp.single m 1)) / seqNorm 1 p (Finsupp.single m 1) := by
  have E : (Finsupp.single m z : Seq 1) = fun n => z * Finsupp.single m (1:ℂ) n := by
    funext n; by_cases h : n=m <;> simp [h]
  have T : jointHartley 1 (Finsupp.single m z) = fun y => z * jointHartley 1 (Finsupp.single m 1) y := by
    funext y
    unfold jointHartley
    rw [E]
    simp only [Complex.ofReal_one,one_pow,one_mul, mul_assoc,tsum_mul_left]
  have N : freqNorm 1 (Targets.conjExp p) (fun y => z * jointHartley 1 (Finsupp.single m 1) y) =
      ‖z‖ₑ * freqNorm 1 (Targets.conjExp p) (jointHartley 1 (Finsupp.single m 1)) := by
    unfold freqNorm
    simpa [Pi.smul_apply,smul_eq_mul] using eLpNorm_const_smul z
      (jointHartley 1 (Finsupp.single m 1)) (Targets.conjExp p) (freqMeasure 1 1)
  rw [T,N,E,seqNorm_scalar,unit_point_norm p (ne_of_gt (zero_lt_one.trans_le hp)),mul_one,div_one]
  have h0 : (‖z‖ₑ : ℝ≥0∞) ≠ 0 := by simpa using hz
  have ht : (‖z‖ₑ : ℝ≥0∞) ≠ ⊤ := by simp
  rw [mul_comm,ENNReal.mul_div_cancel_right h0 ht]

/-- No nonzero scalar point mass at any lattice site attains the interior
constant; includes all physical spacings through the ratio scaling lemma. -/
theorem hartley_point_nonattainment_candidate (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞)
    (hp : 1 < p) (hp2 : p < 2) (m : Lattice 1) (z : ℂ) (hz : z ≠ 0) :
    freqNorm h (Targets.conjExp p) (jointHartley h (Finsupp.single m z)) / seqNorm h p (Finsupp.single m z) <
      Targets.C (@jointHartley 1) h p := by
  rw [transform_ratio_physical_candidate (@jointHartley 1) h hh p hp.le _ (joint_physical_scale h)
    (charPoly_continuous_bounded (charPoly_joint (Finsupp.single m z))).1,
    hartley_point_scalar_ratio_candidate p hp.le m z hz,
    (scaling_candidate 1 h p (by norm_num) hh hp.le hp2.le).2.1]
  obtain ⟨A,B⟩ := strict_kappa_candidate p hp hp2
  by_cases hm : m=0
  · subst m; rw [hartley_zero_unit_ratio_candidate p hp hp2]; exact A.trans B
  · rw [hartley_nonzero_unit_ratio_candidate m hm p hp hp2]; exact B

private theorem dichotomyExponent : (4/3 : ℝ≥0∞) = ENNReal.ofReal (4/3 : ℝ) := by
  simpa only [ENNReal.ofReal_ofNat] using
    (ENNReal.ofReal_div_of_pos (x := (4 : ℝ)) (by norm_num : (0 : ℝ) < 3)).symm

private theorem dichotomyExponent_ge_one : (1 : ℝ≥0∞) ≤ 4/3 := by
  calc
    1 = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (4/3 : ℝ) := ENNReal.ofReal_le_ofReal (by norm_num)
    _ = 4/3 := dichotomyExponent.symm

private theorem dichotomyExponent_le_two : (4/3 : ℝ≥0∞) ≤ 2 := by
  calc
    4/3 = ENNReal.ofReal (4/3 : ℝ) := dichotomyExponent
    _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by norm_num)
    _ = 2 := ENNReal.ofReal_ofNat 2

private theorem dichotomyConjugate : Targets.conjExp (4/3) = 4 := by
  unfold Targets.conjExp
  calc
    _ = (ENNReal.ofReal (1 - (4/3 : ℝ)⁻¹))⁻¹ := by
      rw [ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ (4/3 : ℝ)⁻¹),
        ENNReal.ofReal_one, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4/3),
        ← dichotomyExponent]
    _ = ENNReal.ofReal ((1 - (4/3 : ℝ)⁻¹)⁻¹) :=
      (ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 - (4/3 : ℝ)⁻¹)).symm
    _ = ENNReal.ofReal 4 := congrArg ENNReal.ofReal (by norm_num)
    _ = 4 := ENNReal.ofReal_ofNat 4

private theorem dichotomyThreeHalves : (3/2 : ℝ≥0∞) = ENNReal.ofReal (3/2 : ℝ) := by
  simpa only [ENNReal.ofReal_ofNat] using
    (ENNReal.ofReal_div_of_pos (x := (3 : ℝ)) (by norm_num : (0 : ℝ) < 2)).symm

private theorem dichotomyExponent_gt_one : (1 : ℝ≥0∞) < 4/3 := by
  rw [dichotomyExponent, ← ENNReal.ofReal_one]
  exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).1 (by rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]; norm_num)

private theorem dichotomyExponent_lt_two : (4/3 : ℝ≥0∞) < 2 := by
  rw [dichotomyExponent, ← ENNReal.ofReal_ofNat 2]
  exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).1 (by rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]; norm_num)

private theorem dichotomyThreeHalves_ge_one : (1 : ℝ≥0∞) ≤ 3/2 := by
  rw [dichotomyThreeHalves, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

private theorem dichotomyTwo_lt_square : (2 : ℝ≥0∞) < (3/2 : ℝ≥0∞)^ (2 : ℕ) := by
  rw [dichotomyThreeHalves, ← ENNReal.ofReal_pow (by norm_num : 0 ≤ (3/2 : ℝ)),
    ← ENNReal.ofReal_ofNat 2]
  exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).1 (by rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]; norm_num)

/-- Exact fourth moment of the single point witness, using the same
orthogonality calculation as the two-point improvement. -/
theorem kappa_four_thirds_power_candidate : (Targets.kappaIntegral (4/3))^4 = (3/2 : ℝ≥0∞) := by
  rw [kappa_point_candidate (4/3) dichotomyExponent_gt_one dichotomyExponent_lt_two, dichotomyConjugate]
  let F := jointHartley 1 (perturbWitness 0)
  letI : IsFiniteMeasure (freqMeasure 1 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  obtain ⟨hc,M,hM⟩ := charPoly_continuous_bounded (charPoly_joint (perturbWitness 0))
  have hM0 := (norm_nonneg (F 0)).trans (hM 0)
  have H : (∫ y, ‖F y‖^(4:ℝ) ∂freqMeasure 1 1) = 3/2 := by
    have E : (fun y : Frequency 1 => ‖F y‖^(4:ℝ)) = fun y => (cas (y 0))^4 := by
      funext y
      rw [show F y = (cas (y 0) : ℂ) by simpa using perturbWitness_transform 0 y,
        Complex.norm_real,Real.norm_eq_abs,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast, ← abs_pow]
      exact abs_of_nonneg (by positivity)
    rw [E]
    have hcG : Continuous (fun t : ℝ => cas t ^ (4 : ℕ)) := by
      unfold cas
      fun_prop
    have Hmap := integral_map (μ := freqMeasure 1 1)
      (measurable_pi_apply (0 : Fin 1)).aemeasurable hcG.aestronglyMeasurable
    rw [freqMeasure_eval (0 : Fin 1)] at Hmap
    refine Hmap.symm.trans ?_
    have I := twoPoint_fourth_integral (0 : ℝ)
    simp only [zero_mul, sub_zero, zero_pow (by decide : (4 : ℕ) ≠ 0), add_zero, mul_zero] at I
    rw [integral_complex_ofReal] at I
    have J := congrArg Complex.re I
    norm_num at J ⊢
    exact J
  change (eLpNorm F 4 (freqMeasure 1 1))^4 = _
  rw [bounded_eLpNorm_formula F hc M hM0 hM 4 (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat]
  rw [H, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num [ENNReal.rpow_one, dichotomyThreeHalves]

theorem beta_four_thirds_power_candidate : (ENNReal.ofReal (Targets.beta (4/3)))^4 = (2 : ℝ≥0∞) := by
  unfold Targets.beta Targets.reciprocal
  have E : (((4/3 : ℝ≥0∞)⁻¹).toReal - 1/2) = (1/4 : ℝ) := by norm_num
  rw [E]
  calc
    _ = ENNReal.ofReal ((Real.rpow 2 (1/4)) ^ (4 : ℕ)) :=
      (ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (1/4)) 4).symm
    _ = ENNReal.ofReal 2 := by
      congr 1
      change ((2 : ℝ) ^ (1/4 : ℝ)) ^ (4 : ℕ) = 2
      calc
        _ = (2 : ℝ) ^ ((1/4 : ℝ) * (4 : ℝ)) := by
          rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        _ = 2 := by norm_num [Real.rpow_one]
    _ = 2 := ENNReal.ofReal_ofNat 2

/-- Explicit fourth-exponent separation chain, in the original constants. -/
theorem fourth_exponent_chain_candidate (d : ℕ) (h : ℝ) (hd : 2 ≤ d) (hh : 0 < h) :
    ((3/2 : ℝ≥0∞) ^ ((d:ℝ)/4)) ≤ Targets.C (@sepHartley d) h (4/3) ∧
    ((2:ℝ≥0∞)^(1/4:ℝ)) < ((3/2 : ℝ≥0∞)^((d:ℝ)/4)) ∧
    Targets.C (@jointHartley d) h (4/3) ≤ (2:ℝ≥0∞)^(1/4:ℝ) := by
  have H := jointHYAll_candidate.1 d h (4/3) (by omega) hh dichotomyExponent_ge_one dichotomyExponent_le_two
  have K : Targets.kappaIntegral (4/3) = (3/2 : ℝ≥0∞)^(1/4:ℝ) := by
    have E := kappa_four_thirds_power_candidate
    rw [← ENNReal.rpow_natCast] at E
    have E' := congrArg (fun x : ℝ≥0∞ => x^(1/4:ℝ)) E
    dsimp only at E'
    rw [← ENNReal.rpow_mul] at E'
    norm_num [ENNReal.rpow_one] at E'
    exact E'
  have B : ENNReal.ofReal (Targets.beta (4/3)) = (2:ℝ≥0∞)^(1/4:ℝ) := by
    have E := beta_four_thirds_power_candidate
    rw [← ENNReal.rpow_natCast] at E
    have E' := congrArg (fun x : ℝ≥0∞ => x^(1/4:ℝ)) E
    dsimp only at E'
    rw [← ENNReal.rpow_mul] at E'
    norm_num [ENNReal.rpow_one] at E'
    exact E'
  have P := H.2.2.2.2.2.1.trans H.2.2.2.2.2.2.1
  rw [K,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,show (1/4:ℝ)*d=(d:ℝ)/4 by ring] at P
  refine ⟨P,?_,?_⟩
  · apply (ENNReal.rpow_lt_rpow_iff (by norm_num : (0:ℝ)<4)).mp
    rw [← ENNReal.rpow_mul,← ENNReal.rpow_mul]
    norm_num only [show (1/4:ℝ)*4=1 by norm_num,ENNReal.rpow_one,show (d:ℝ)/4*4=d by ring]
    rw [ENNReal.rpow_natCast]
    exact dichotomyTwo_lt_square.trans_le (pow_le_pow_right₀ dichotomyThreeHalves_ge_one hd)
  · rw [H.2.2.2.1,← B]; exact H.2.2.2.2.1

/-- Growth to infinity follows directly from the geometric lower bound. -/
theorem sep_constant_growth_candidate (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞) (hp : 1 ≤ p) (hp2 : p < 2) :
    Tendsto (fun d : ℕ => Targets.C (@sepHartley d) h p) atTop (𝓝 ⊤) := by
  have K := kappa_strict_below_two_candidate p hp hp2
  have ht : Targets.kappaIntegral p ≠ ⊤ := by
    exact ne_of_lt ((kappa_bounds_all_candidate p hp hp2.le).2.trans_lt
      (lt_top_iff_ne_top.mpr (hartley_constant_finite_candidate p hp hp2.le)))
  have kr : 1 < (Targets.kappaIntegral p).toReal := by
    have H := (ENNReal.toReal_lt_toReal (by norm_num : (1:ℝ≥0∞)≠⊤) ht).2 K
    simpa using H
  have L : Tendsto (fun d : ℕ => ((Targets.kappaIntegral p).toReal)^d) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt kr
  have L' := ENNReal.tendsto_ofReal_nhds_top.2 L
  have E (d : ℕ) : ENNReal.ofReal (((Targets.kappaIntegral p).toReal)^d) = (Targets.kappaIntegral p)^d := by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal ht]
  simp only [E] at L'
  apply ENNReal.tendsto_nhds_top
  intro n
  filter_upwards [ENNReal.tendsto_nhds_top_iff_nat.mp L' n,eventually_ge_atTop 1] with d hd hd'
  have H := jointHYAll_candidate.1 d h p (by omega) hh hp hp2.le
  exact hd.trans_le (H.2.2.2.2.2.1.trans H.2.2.2.2.2.2.1)

/-- All four clauses of the manuscript corollary, using the integral
normalization of kappa. Every premise is present in the printed result. -/
def Targets.HYDichotomyAll : Prop :=
  (∀ h : ℝ, 0 < h → ∀ p : ℝ≥0∞, 1 < p → p < 2 →
    1 < kappaIntegral p ∧ kappaIntegral p < C (@jointHartley 1) h p ∧
    ∀ (m : Lattice 1) (z : ℂ), z ≠ 0 →
      freqNorm h (conjExp p) (jointHartley h (Finsupp.single m z)) / seqNorm h p (Finsupp.single m z) < C (@jointHartley 1) h p) ∧
  (∀ (d : ℕ) (h : ℝ) (p : ℝ≥0∞), 0 < d → 0 < h → 1 ≤ p → p ≤ 2 →
    C (@sepHartley d) h p / C (@jointHartley d) h p = (C (@jointHartley 1) 1 p)^(d-1)) ∧
  StrictSeparation ∧
  (∀ (d : ℕ) (h : ℝ), 0 < d → 0 < h → C (@sepHartley d) h 2 = C (@jointHartley d) h 2) ∧
  (∀ (h : ℝ) (p : ℝ≥0∞), 0 < h → 1 ≤ p → p < 2 →
    (∀ d : ℕ, 0 < d → (kappaIntegral p)^d ≤ C (@sepHartley d) h p ∧ C (@jointHartley d) h p = C (@jointHartley 1) 1 p) ∧
    Tendsto (fun d : ℕ => C (@sepHartley d) h p) atTop (𝓝 ⊤)) ∧
  (∀ (d : ℕ) (h : ℝ), 2 ≤ d → 0 < h →
    ((3/2 : ℝ≥0∞)^((d:ℝ)/4)) ≤ C (@sepHartley d) h (4/3) ∧
    ((2:ℝ≥0∞)^(1/4:ℝ)) < ((3/2 : ℝ≥0∞)^((d:ℝ)/4)) ∧
    C (@jointHartley d) h (4/3) ≤ (2:ℝ≥0∞)^(1/4:ℝ))

theorem HYDichotomyAll_candidate : Targets.HYDichotomyAll := by
  refine ⟨?_,dimension_ratio_all_candidate,strict_separation_integrated_candidate,?_,?_,fourth_exponent_chain_candidate⟩
  · intro h hh p hp hp2
    obtain ⟨A,B⟩ := interior_kappa_comparison_candidate h p hh hp hp2
    exact ⟨A,B,fun m z hz => hartley_point_nonattainment_candidate h hh p hp hp2 m z hz⟩
  · intro d h hd hh
    obtain ⟨_,J,S⟩ := C_two_all_candidate d h hd hh
    exact S.trans J.symm
  · intro h p hh hp hp2
    refine ⟨?_,sep_constant_growth_candidate h hh p hp hp2⟩
    intro d hd
    have H := jointHYAll_candidate.1 d h p hd hh hp hp2.le
    exact ⟨H.2.2.2.2.2.1.trans H.2.2.2.2.2.2.1,H.2.2.1.symm⟩

example : Targets.HYDichotomyAll := HYDichotomyAll_candidate
end Hartley
