import Hartley.StrictWitness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Hartley

/-- Identification of the shifted cosine moment with the actual unshifted
mean in the manuscript, using translation over one full period. -/
theorem cosineMoment_shift_candidate (c r : ℝ) : cosineMoment c r = cosineMoment 0 r := by
  let F : ℝ → ℝ := fun t => (Real.cos t ^ 2)^r
  have hper : Function.Periodic F (2*Real.pi) := by
    intro t
    simp [F,Real.cos_add_two_pi]
  have H := hper.intervalIntegral_add_eq (-Real.pi-c) (-Real.pi)
  have E : -Real.pi-c+2*Real.pi=Real.pi-c := by ring
  rw [E,show -Real.pi+2*Real.pi=Real.pi by ring] at H
  have hab : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have I : (∫ t in -Real.pi..Real.pi, F (t-c)) =
      ∫ t in -Real.pi..Real.pi, F t :=
    (intervalIntegral.integral_comp_sub_right F c).trans H
  have S : (∫ t in Set.Ioc (-Real.pi) Real.pi, F (t-c)) =
      ∫ t in Set.Ioc (-Real.pi) Real.pi, F t := by
    simpa only [intervalIntegral.integral_of_le hab] using I
  unfold cosineMoment circleInterval
  simp only [integral_smul_measure, integral_Icc_eq_integral_Ioc, cosineSquare, sub_zero]
  exact congrArg (fun v : ℝ => (ENNReal.ofReal ((2 * Real.pi)⁻¹)).toReal • v) S

/-- Exact second moment extracted from the actual unit-spacing Parseval
candidate, not a separate assumption about the cosine mean. -/
theorem cosineMoment_one_candidate : cosineMoment (Real.pi/4) 1 = 1/2 := by
  have H := perturbWitness_freqPower_candidate 0 (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
  rw [joint_finite_l2_candidate,perturbWitness_zero,unit_point_norm 2 (by norm_num)] at H
  have H' : (1 : ℝ≥0∞) = ENNReal.ofReal (2*cosineMoment (Real.pi/4) 1) := by
    norm_num only [ENNReal.toReal_ofNat, ENNReal.one_rpow, zero_mul, add_zero,
      Real.one_rpow, mul_one, div_self (by norm_num : (2:ℝ) ≠ 0),
      Real.rpow_ofNat, Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))] at H
    simpa only [cosineMoment, Real.rpow_one] using H
  have hm := cosineMoment_pos_candidate 1 (by norm_num)
  have J := congrArg ENNReal.toReal H'
  rw [ENNReal.toReal_one,ENNReal.toReal_ofReal (by positivity)] at J
  linarith

/-- Strict probability-space power inequality with explicit positive gap.
Here X = 2 cos²ψ has expectation one and differs from one at ψ=0. -/
theorem cosineMoment_strict_candidate (r : ℝ) (hr : 1 < r) :
    1 < (2:ℝ)^r * cosineMoment (Real.pi/4) r := by
  let X : ℝ → ℝ := fun t => 2*cosineSquare (Real.pi/4) t
  let G : ℝ → ℝ := fun t => (X t)^r - (1+r*(X t-1))
  have hX : Continuous X := continuous_const.mul (cosineSquare_continuous _)
  have hG : Continuous G := ((Real.continuous_rpow_const (by linarith : 0 ≤ r)).comp hX).sub (by fun_prop)
  have hX0 (t : ℝ) : 0 ≤ X t := mul_nonneg (by norm_num) (cosineSquare_bounds _ t).1
  have hG0 (t : ℝ) : 0 ≤ G t := by
    have H := one_add_mul_self_le_rpow_one_add (s := X t-1) (by linarith [hX0 t]) hr.le
    simpa only [show 1+(X t-1)=X t by ring, G, sub_nonneg] using H
  have hGpos : 0 < G (Real.pi/4) := by
    have H := one_add_mul_self_lt_rpow_one_add (s := (1:ℝ)) (by norm_num) (by norm_num) hr
    have Htwo : 1 + r < (2 : ℝ)^r := by
      simpa only [mul_one, one_add_one_eq_two] using H
    have HXtwo : X (Real.pi/4) = 2 := by
      simp [X, cosineSquare]
    change 0 < (X (Real.pi/4))^r - (1 + r * (X (Real.pi/4) - 1))
    rw [HXtwo]
    apply sub_pos.mpr
    calc
      1 + r * ((2 : ℝ) - 1) = 1 + r := by ring
      _ < (2 : ℝ)^r := Htwo
  have J := circle_positive_candidate G hG hG0 (Real.pi/4) (by constructor <;> linarith [Real.pi_pos]) hGpos
  have hI : Integrable (fun t => (X t)^r) circleInterval :=
    circle_integrable_continuous_candidate _ ((Real.continuous_rpow_const (by linarith : 0 ≤ r)).comp hX)
  have hL := circle_integrable_continuous_candidate (fun t => 1+r*(X t-1)) (by fun_prop)
  change 0 < ∫ t, (X t)^r-(1+r*(X t-1)) ∂circleInterval at J
  rw [integral_sub hI hL] at J
  have E : (fun t => (X t)^r) = fun t => (2:ℝ)^r*(cosineSquare (Real.pi/4) t)^r := by
    funext t; exact Real.mul_rpow (by norm_num) (cosineSquare_bounds _ t).1
  have hx : (∫ t, X t ∂circleInterval) = 1 := by
    unfold X
    rw [integral_const_mul]
    change 2 * (∫ t, cosineSquare (Real.pi/4) t ∂circleInterval) = _
    have H := cosineMoment_one_candidate
    simp only [cosineMoment,Real.rpow_one] at H
    rw [H]; norm_num
  have h1 : (∫ _ : ℝ, (1:ℝ) ∂circleInterval)=1 := by simp [integral_const,Measure.real,circleInterval_mass]
  have hiX := circle_integrable_continuous_candidate X hX
  have hi1 := circle_integrable_continuous_candidate (fun _ : ℝ => (1:ℝ)) continuous_const
  have Hlin : (∫ t, 1+r*(X t-1) ∂circleInterval)=1 := by
    have hsub : Integrable (fun t => X t - 1) circleInterval := hiX.sub hi1
    have hmul : Integrable (fun t => r * (X t - 1)) circleInterval :=
      hsub.const_mul r
    have Hsplit : (∫ t, 1 + r * (X t - 1) ∂circleInterval) =
        (∫ t, (1 : ℝ) ∂circleInterval) +
          ∫ t, r * (X t - 1) ∂circleInterval :=
      integral_add hi1 hmul
    have Hsub : (∫ t, X t - 1 ∂circleInterval) =
        (∫ t, X t ∂circleInterval) - ∫ t, (1 : ℝ) ∂circleInterval :=
      integral_sub hiX hi1
    calc
      _ = (∫ t, (1 : ℝ) ∂circleInterval) +
          (∫ t, r * (X t - 1) ∂circleInterval) := Hsplit
      _ = 1 := by rw [integral_const_mul, Hsub, hx, h1]; ring
  rw [E,integral_const_mul,Hlin] at J
  change 0 < (2:ℝ)^r*cosineMoment (Real.pi/4) r-1 at J
  linarith

/-- One-dimensional point-mass lower bound, expressed on the actual norm
before identifying the manuscript's Gamma representation of M_q. -/
theorem strict_unit_point_candidate (p : ℝ≥0∞) (hp : 1 < p) (hp2 : p < 2) :
    1 < freqNorm 1 (Targets.conjExp p) (jointHartley 1 (perturbWitness 0)) := by
  let q := Targets.conjExp p
  obtain ⟨hq,hqt,P,Q,hqp⟩ := interior_conjugate_candidate p hp hp2
  have H := perturbWitness_freqPower_candidate 0 (by norm_num) (by norm_num) q ((zero_le (2 : ℝ≥0∞)).trans_lt hq) hqt
  simp only [zero_mul,add_zero,Real.one_rpow,mul_one] at H
  have E : (Real.sqrt 2)^q.toReal = (2:ℝ)^(q.toReal/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
    congr 1
    ring
  rw [E] at H
  have J := cosineMoment_strict_candidate (q.toReal/2) (by linarith)
  change 1 < (2:ℝ)^(q.toReal/2) * (∫ t, (cosineSquare (Real.pi/4) t)^(q.toReal/2) ∂circleInterval) at J
  have L : (1:ℝ≥0∞)^q.toReal < (freqNorm 1 q (jointHartley 1 (perturbWitness 0)))^q.toReal := by
    rw [ENNReal.one_rpow,H]
    have Hreal := (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < (2:ℝ)^(q.toReal/2) * (∫ t, (cosineSquare (Real.pi/4) t)^(q.toReal/2) ∂circleInterval))).2 J
    simpa using Hreal
  exact (ENNReal.rpow_lt_rpow_iff (by linarith : 0 < q.toReal)).mp L

/-- Manuscript κ_p expressed using its cosine integral (not the Gamma
identity, which is not needed for the strict comparison). -/
noncomputable def Targets.kappaIntegral (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p = 1 then ENNReal.ofReal (Real.sqrt 2) else
    ENNReal.ofReal (Real.sqrt 2 * (cosineMoment 0 ((Targets.conjExp p).toReal/2))^(1/(Targets.conjExp p).toReal))

theorem kappa_point_candidate (p : ℝ≥0∞) (hp : 1 < p) (hp2 : p < 2) :
    Targets.kappaIntegral p = freqNorm 1 (Targets.conjExp p) (jointHartley 1 (perturbWitness 0)) := by
  let q := Targets.conjExp p
  obtain ⟨hq,hqt,P,Q,hqp⟩ := interior_conjugate_candidate p hp hp2
  have H := perturbWitness_freqPower_candidate 0 (by norm_num) (by norm_num) q ((zero_le (2 : ℝ≥0∞)).trans_lt hq) hqt
  simp only [zero_mul,add_zero,Real.one_rpow,mul_one] at H
  change (freqNorm 1 q (jointHartley 1 (perturbWitness 0)))^q.toReal = ENNReal.ofReal ((Real.sqrt 2)^q.toReal*cosineMoment (Real.pi/4) (q.toReal/2)) at H
  rw [cosineMoment_shift_candidate] at H
  have hm : 0 ≤ cosineMoment 0 (q.toReal/2) := by
    rw [← cosineMoment_shift_candidate (Real.pi/4)]
    exact (cosineMoment_pos_candidate _ (by linarith)).le
  unfold Targets.kappaIntegral
  rw [if_neg (ne_of_gt hp)]
  change ENNReal.ofReal (Real.sqrt 2 * (cosineMoment 0 (q.toReal/2))^(1/q.toReal)) = _
  have E : (ENNReal.ofReal (Real.sqrt 2 * (cosineMoment 0 (q.toReal/2))^(1/q.toReal)))^q.toReal =
      (freqNorm 1 q (jointHartley 1 (perturbWitness 0)))^q.toReal := by
    rw [H,ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hm _)) (by linarith),
      Real.mul_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg hm _),← Real.rpow_mul hm,
      show 1/q.toReal*q.toReal=1 by field_simp [show q.toReal ≠ 0 by linarith],Real.rpow_one]
  exact le_antisymm ((ENNReal.rpow_le_rpow_iff (show 0 < q.toReal by linarith)).mp E.le)
    ((ENNReal.rpow_le_rpow_iff (show 0 < q.toReal by linarith)).mp E.ge)

/-- Interior κ comparison: all exponents, actual C and actual cosine mean. -/
theorem strict_kappa_candidate (p : ℝ≥0∞) (hp : 1 < p) (hp2 : p < 2) :
    1 < Targets.kappaIntegral p ∧ Targets.kappaIntegral p < Targets.C (@jointHartley 1) 1 p := by
  rw [kappa_point_candidate p hp hp2]
  exact ⟨strict_unit_point_candidate p hp hp2,strict_point_ratio_candidate p hp hp2⟩

/-- The remaining finiteness premise is explicit: an infinite supremum would
make strict comparison of C and its power false. It is not discharged here. -/
theorem strict_separation_from_finite_candidate
    (hfinite : ∀ p : ℝ≥0∞, 1 < p → p < 2 → Targets.C (@jointHartley 1) 1 p ≠ ⊤) : Targets.StrictSeparation := by
  intro d h p hd hh hp hp2
  rcases eq_or_lt_of_le hp with he | hi
  · subst p; exact strict_separation_one_candidate d h hd hh
  rw [joint_dimension_all_candidate d h p (by omega) hh hp hp2.le,
    exact_tensorization_candidate d h p (by omega) hh hp hp2.le]
  let C := Targets.C (@jointHartley 1) 1 p
  have hC : 1 < C := (strict_kappa_candidate p hi hp2).1.trans (strict_kappa_candidate p hi hp2).2
  have hCt := hfinite p hi hp2
  have hC0 : C ≠ 0 := ne_of_gt (zero_lt_one.trans hC)
  have H : C < C^2 := by
    have E : C*1 < C*C := by
      exact (ENNReal.mul_lt_mul_left hC0 hCt).2 hC
    simpa [pow_two] using E
  exact H.trans_le (pow_le_pow_right₀ hC.le hd)

/-- Exact ratio, conditional only on finiteness and nonzero of the
one-dimensional constant. Both transform identities are existing candidates. -/
theorem dimension_ratio_candidate (d : ℕ) (h : ℝ) (p : ℝ≥0∞) (hd : 0 < d) (hh : 0 < h)
    (hp : 1 ≤ p) (hp2 : p ≤ 2) (h0 : Targets.C (@jointHartley 1) 1 p ≠ 0)
    (ht : Targets.C (@jointHartley 1) 1 p ≠ ⊤) :
    Targets.C (@sepHartley d) h p / Targets.C (@jointHartley d) h p = (Targets.C (@jointHartley 1) 1 p)^(d-1) := by
  rw [exact_tensorization_candidate d h p hd hh hp hp2,joint_dimension_all_candidate d h p hd hh hp hp2]
  have E : d = (d-1)+1 := by omega
  conv_lhs => rw [E,pow_succ]
  exact ENNReal.mul_div_cancel_right h0 ht

/-- Independent target for the strict integral-κ comparison of part (i),
with physical spacing restored. Nonattainment at arbitrary point masses
and the other clauses of the corollary are tracked separately. -/
def Targets.InteriorKappaComparison : Prop := ∀ (h : ℝ) (p : ℝ≥0∞),
  0 < h → 1 < p → p < 2 →
  1 < Targets.kappaIntegral p ∧ Targets.kappaIntegral p < Targets.C (@jointHartley 1) h p

theorem interior_kappa_comparison_candidate : Targets.InteriorKappaComparison := by
  intro h p hh hp hp2
  rw [(scaling_candidate 1 h p (by norm_num) hh hp.le hp2.le).2.1]
  exact strict_kappa_candidate p hp hp2

example : Targets.InteriorKappaComparison := interior_kappa_comparison_candidate

end Hartley
