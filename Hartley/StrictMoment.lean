import Hartley.TensorExtremizers
import Hartley.FourthMomentWitness
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
namespace Hartley

/-- Square of the cosine, with arbitrary phase offset. Working with its
nonnegative square avoids differentiating an absolute value at a zero. -/
noncomputable def cosineSquare (c t : ℝ) : ℝ := Real.cos (t-c)^2

noncomputable def cosineMoment (c r : ℝ) : ℝ :=
  ∫ t, (cosineSquare c t)^r ∂circleInterval

theorem cosineSquare_bounds (c t : ℝ) : 0 ≤ cosineSquare c t ∧ cosineSquare c t ≤ 1 := by
  unfold cosineSquare
  constructor
  · positivity
  · nlinarith [Real.sin_sq_add_cos_sq (t-c), sq_nonneg (Real.sin (t-c))]

theorem cosineSquare_continuous (c : ℝ) : Continuous (cosineSquare c) := by
  unfold cosineSquare
  fun_prop

theorem circle_integrable_continuous_candidate (F : ℝ → ℝ) (hF : Continuous F) :
    Integrable F circleInterval := by
  unfold circleInterval
  apply Integrable.smul_measure
  · exact hF.continuousOn.integrableOn_compact isCompact_Icc
  · exact ENNReal.ofReal_ne_top

/-- A continuous nonnegative integrand positive at an interior point has
positive integral on the original normalized circle interval. -/
theorem circle_positive_candidate (F : ℝ → ℝ) (hF : Continuous F)
    (hn : ∀ t, 0 ≤ F t) (t : ℝ) (ht : t ∈ Set.Ioo (-Real.pi) Real.pi)
    (hpos : 0 < F t) : 0 < ∫ x, F x ∂circleInterval := by
  let U := Set.Ioo (-Real.pi) Real.pi ∩ {x | 0 < F x}
  have hU : IsOpen U := isOpen_Ioo.inter (isOpen_lt continuous_const hF)
  have htU : t ∈ U := ⟨ht,hpos⟩
  have hs : U ⊆ Set.Icc (-Real.pi) Real.pi := fun x hx => ⟨hx.1.1.le,hx.1.2.le⟩
  have hvol : 0 < (volume : Measure ℝ) U := hU.measure_pos volume ⟨t,htU⟩
  have hm : 0 < circleInterval U := by
    unfold circleInterval
    rw [Measure.smul_apply, Measure.restrict_apply hU.measurableSet, Set.inter_eq_left.mpr hs, smul_eq_mul]
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (by positivity), hvol⟩
  apply (integral_pos_iff_support_of_nonneg (fun x => hn x) (circle_integrable_continuous_candidate F hF)).2
  exact hm.trans_le (measure_mono (fun x hx => ne_of_gt hx.2))

/-- Fundamental-theorem-of-calculus proof of the cosine moment recurrence.
This replaces the Gamma-function calculation in the printed proof without
changing the moment or its exponent domain. -/
theorem cosineMoment_recurrence_candidate (c r : ℝ) (hr : 1 < r) :
    (2*r+2)*cosineMoment c (r+1) = (2*r+1)*cosineMoment c r := by
  let P : ℝ → ℝ := fun t => Real.sin (t-c)*Real.cos (t-c)*(cosineSquare c t)^r
  let D : ℝ → ℝ := fun t => (2*r+2)*(cosineSquare c t)^(r+1) - (2*r+1)*(cosineSquare c t)^r
  have hD : Continuous D := by
    unfold D
    exact (continuous_const.mul ((Real.continuous_rpow_const (by linarith : 0 ≤ r+1)).comp (cosineSquare_continuous c))).sub
      (continuous_const.mul ((Real.continuous_rpow_const (by linarith : 0 ≤ r)).comp (cosineSquare_continuous c)))
  have hder (t : ℝ) : HasDerivAt P (D t) t := by
    have ht : HasDerivAt (fun x : ℝ => x-c) 1 t := by simpa using (hasDerivAt_id t).sub_const c
    have hc : HasDerivAt (fun x => Real.cos (x-c)) (-Real.sin (t-c)) t := by simpa using (Real.hasDerivAt_cos (t-c)).comp t ht
    have hs : HasDerivAt (fun x => Real.sin (x-c)) (Real.cos (t-c)) t := by simpa using (Real.hasDerivAt_sin (t-c)).comp t ht
    have hx : HasDerivAt (cosineSquare c) (2*Real.cos (t-c)*(-Real.sin (t-c))) t := by
      convert hc.pow 2 using 1 <;> simp <;> ring
    have hp := (Real.hasDerivAt_rpow_const (x := cosineSquare c t) (p := r) (Or.inr hr.le)).comp t hx
    have H := (hs.mul hc).mul hp
    convert H using 1
    let X := cosineSquare c t
    have hX : 0 ≤ X := (cosineSquare_bounds c t).1
    have htrig : Real.sin (t-c)^2 + Real.cos (t-c)^2 = 1 := Real.sin_sq_add_cos_sq _
    change (2*r+2)*X^(r+1) - (2*r+1)*X^r =
      (Real.cos (t-c)*Real.cos (t-c) + Real.sin (t-c)*(-Real.sin (t-c)))*X^r +
        (Real.sin (t-c)*Real.cos (t-c))*((r*X^(r-1))*(2*Real.cos (t-c)*(-Real.sin (t-c))))
    by_cases hz : X = 0
    · have hc0 : Real.cos (t-c) = 0 := by dsimp [X,cosineSquare] at hz; nlinarith
      simp [hz, hc0, Real.zero_rpow (by linarith : r ≠ 0),
        Real.zero_rpow (by linarith : r+1 ≠ 0)]
    · have hXp : 0 < X := lt_of_le_of_ne hX (Ne.symm hz)
      have E1 : X^(r-1)*X = X^r := by
        calc
          X^(r-1)*X = X^(r-1)*X^(1:ℝ) := by rw [Real.rpow_one]
          _ = X^r := by rw [← Real.rpow_add hXp, show r-1+1=r by ring]
      have E2 : X^r*X = X^(r+1) := by
        calc
          X^r*X = X^r*X^(1:ℝ) := by rw [Real.rpow_one]
          _ = X^(r+1) := by rw [← Real.rpow_add hXp]
      rw [← E2]
      have E3 : Real.cos (t-c)*Real.cos (t-c) = X := by simp [X,cosineSquare,pow_two]
      calc
        _ = (X-Real.sin (t-c)^2)*X^r - 2*r*Real.sin (t-c)^2*X^r := by
          have E4 : Real.sin (t-c)^2 + X = 1 := by simpa [X,cosineSquare] using htrig
          linear_combination ((2*r+1)*X^r) * E4
        _ = _ := by rw [← E1, ← E3]; ring
  have hend : P Real.pi = P (-Real.pi) := by
    unfold P cosineSquare
    rw [show Real.pi-c = (-Real.pi-c)+2*Real.pi by ring, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have I := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    (hD.intervalIntegrable (-Real.pi) Real.pi)
  rw [hend, sub_self] at I
  have H : (∫ t, D t ∂circleInterval) = 0 := by
    unfold circleInterval
    rw [integral_smul_measure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), I, smul_zero]
  unfold D at H
  rw [integral_sub, integral_const_mul, integral_const_mul] at H
  · exact sub_eq_zero.mp H
  · exact (circle_integrable_continuous_candidate _ ((Real.continuous_rpow_const (by linarith : 0 ≤ r+1)).comp (cosineSquare_continuous c))).const_mul _
  · exact (circle_integrable_continuous_candidate _ ((Real.continuous_rpow_const (by linarith : 0 ≤ r)).comp (cosineSquare_continuous c))).const_mul _

/-- Positivity of the actual moment, not a postulated scalar constant. -/
theorem cosineMoment_pos_candidate (r : ℝ) (hr : 0 < r) : 0 < cosineMoment (Real.pi/4) r := by
  unfold cosineMoment
  apply circle_positive_candidate _ ((Real.continuous_rpow_const hr.le).comp (cosineSquare_continuous _))
    (fun t => Real.rpow_nonneg (cosineSquare_bounds _ t).1 _) (Real.pi/4)
  · constructor <;> linarith [Real.pi_pos]
  · simp [cosineSquare]

/-- First variation of the exact two-harmonic perturbation, written with
squared cosines. This is the positive linear term in the manuscript. -/
theorem cosineMoment_variation_candidate (r : ℝ) (hr : 1 < r) :
    (∫ t, (cosineSquare (Real.pi/4) t)^r * (4*cosineSquare (Real.pi/4) t-3) ∂circleInterval) =
      ((r-1)/(r+1))*cosineMoment (Real.pi/4) r := by
  let c := Real.pi/4
  have hI (s : ℝ) (hs : 0 ≤ s) : Integrable (fun t => (cosineSquare c t)^s) circleInterval :=
    circle_integrable_continuous_candidate _ ((Real.continuous_rpow_const hs).comp (cosineSquare_continuous c))
  have E : (fun t => (cosineSquare c t)^r*(4*cosineSquare c t-3)) =
      fun t => 4*(cosineSquare c t)^(r+1)-3*(cosineSquare c t)^r := by
    funext t
    have H : (cosineSquare c t)^r*cosineSquare c t = (cosineSquare c t)^(r+1) := by
      by_cases h : cosineSquare c t = 0
      · simp [h, Real.zero_rpow (by linarith : r ≠ 0), Real.zero_rpow (by linarith : r+1 ≠ 0)]
      · calc
          (cosineSquare c t)^r*cosineSquare c t = (cosineSquare c t)^r*(cosineSquare c t)^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add (lt_of_le_of_ne (cosineSquare_bounds c t).1 (Ne.symm h))]
    calc
      _ = 4*((cosineSquare c t)^r*cosineSquare c t)-3*(cosineSquare c t)^r := by ring
      _ = _ := by rw [H]
  change (∫ t, (cosineSquare c t)^r*(4*cosineSquare c t-3) ∂circleInterval) = _
  rw [E, integral_sub ((hI _ (by linarith)).const_mul _) ((hI r (by linarith : 0 ≤ r)).const_mul _), integral_const_mul, integral_const_mul]
  change 4*cosineMoment c (r+1)-3*cosineMoment c r = _
  have H := cosineMoment_recurrence_candidate c r hr
  field_simp [show r+1 ≠ 0 by linarith]
  nlinarith [H]

end Hartley

namespace Hartley

/-- A real power of the multiplicative perturbation of cos ψ. Restricting
s ≤ 1/4 keeps the factor nonnegative; this is sufficient for strictness. -/
theorem perturbation_pointwise_candidate (r s t : ℝ) (hr : 1 < r) (hs : 0 ≤ s) (hs4 : s ≤ 1/4) :
    (cosineSquare (Real.pi/4) t)^r * (1+s*(4*cosineSquare (Real.pi/4) t-3))^(2*r) ≥
      (cosineSquare (Real.pi/4) t)^r * (1+2*r*s*(4*cosineSquare (Real.pi/4) t-3)) := by
  let X := cosineSquare (Real.pi/4) t
  have hX := cosineSquare_bounds (Real.pi/4) t
  have h : -1 ≤ s*(4*X-3) := by
    nlinarith [mul_nonneg hs hX.1]
  have H : 1+(2*r)*(s*(4*X-3)) ≤ (1+s*(4*X-3))^(2*r) :=
    one_add_mul_self_le_rpow_one_add h (by linarith : 1 ≤ 2*r)
  have E : 1+2*r*s*(4*X-3) = 1+(2*r)*(s*(4*X-3)) := by ring
  change X^r * _ ≥ X^r * (1+2*r*s*(4*X-3))
  rw [E]
  exact mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hX.1 _)

/-- Integrated lower bound for the true two-harmonic moment. -/
theorem perturbation_integrated_candidate (r s : ℝ) (hr : 1 < r) (hs : 0 ≤ s) (hs4 : s ≤ 1/4) :
    cosineMoment (Real.pi/4) r * (1+(2*r*(r-1)/(r+1))*s) ≤
      ∫ t, (cosineSquare (Real.pi/4) t)^r * (1+s*(4*cosineSquare (Real.pi/4) t-3))^(2*r) ∂circleInterval := by
  let X := cosineSquare (Real.pi/4)
  have hX := cosineSquare_continuous (Real.pi/4)
  have hpow := (Real.continuous_rpow_const (by linarith : 0 ≤ r)).comp hX
  have hlin : Continuous (fun t => 1+s*(4*X t-3)) := by fun_prop
  have hupper : Continuous (fun t => (X t)^r*(1+s*(4*X t-3))^(2*r)) :=
    hpow.mul ((Real.continuous_rpow_const (by linarith : 0 ≤ 2*r)).comp hlin)
  have hcross : Continuous (fun t => (X t)^r*(4*X t-3)) := by fun_prop
  have hI : Integrable (fun t => (X t)^r) circleInterval :=
    circle_integrable_continuous_candidate _ hpow
  have hJ : Integrable (fun t => (X t)^r*(4*X t-3)) circleInterval :=
    circle_integrable_continuous_candidate _ hcross
  have H := integral_mono (hI.add (hJ.const_mul (2*r*s)))
    (circle_integrable_continuous_candidate _ hupper) (fun t => by
      have H := perturbation_pointwise_candidate r s t hr hs hs4
      change (X t)^r + 2*r*s*((X t)^r*(4*X t-3)) ≤ _
      calc
        _ = (X t)^r*(1+2*r*s*(4*X t-3)) := by ring
        _ ≤ _ := H)
  have Hsplit : (∫ t, (X t)^r + 2*r*s*((X t)^r*(4*X t-3)) ∂circleInterval) =
      (∫ t, (X t)^r ∂circleInterval) +
        ∫ t, 2*r*s*((X t)^r*(4*X t-3)) ∂circleInterval :=
    integral_add hI (hJ.const_mul (2*r*s))
  change (∫ t, (X t)^r + 2*r*s*((X t)^r*(4*X t-3)) ∂circleInterval) ≤ _ at H
  rw [Hsplit, integral_const_mul] at H
  change cosineMoment (Real.pi/4) r + 2*r*s*(∫ t, (cosineSquare (Real.pi/4) t)^r*(4*cosineSquare (Real.pi/4) t-3) ∂circleInterval) ≤ _ at H
  rw [cosineMoment_variation_candidate r hr] at H
  convert H using 1 <;> ring

/-- Convex chord estimate; the smaller constant than the paper's derivative
bound is sufficient, and does not depend on a new analytic assumption. -/
theorem perturbation_denominator_candidate (u a : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (ha : 1 ≤ a) :
    (1+u)^a ≤ 1+(2^a-1)*u := by
  have H := (convexOn_rpow ha).2 (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
    (show (2:ℝ) ∈ Set.Ici 0 by norm_num) (sub_nonneg.mpr hu1) hu (by ring : 1-u+u=1)
  have E : (1-u)*1+u*2 = 1+u := by ring
  simp only [smul_eq_mul, E, Real.one_rpow] at H
  convert H using 1
  ring

/-- A concrete s small enough that the order-s gain dominates the order-s^p
cost. This lemma uses all real p>1, not a finite grid of sampled exponents. -/
theorem perturbation_choose_candidate (p A B : ℝ) (hp : 1 < p) (hA : 0 < A) (hB : 0 < B) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1/4 ∧ B*s^p < A*s := by
  let x := (A/(2*B))^(1/(p-1))
  have hx : 0 < x := Real.rpow_pos_of_pos (by positivity) _
  let s := min (1/4 : ℝ) x
  have hs : 0 < s := lt_min (by norm_num) hx
  have hsx : s ≤ x := min_le_right _ _
  refine ⟨s,hs,min_le_left _ _,?_⟩
  have hpow : s^(p-1) ≤ A/(2*B) := by
    calc
      _ ≤ x^(p-1) := Real.rpow_le_rpow hs.le hsx (by linarith)
      _ = A/(2*B) := by
        unfold x
        rw [← Real.rpow_mul (by positivity : 0 ≤ A/(2*B))]
        rw [show 1/(p-1)*(p-1)=1 by field_simp [show p-1 ≠ 0 by linarith], Real.rpow_one]
  have H : s^p = s * s^(p-1) := by
    calc
      _ = s^(1+(p-1)) := by rw [show 1+(p-1)=p by ring]
      _ = s^(1:ℝ) * s^(p-1) := Real.rpow_add hs _ _
      _ = _ := by rw [Real.rpow_one]
  rw [H]
  calc
    B*(s*s^(p-1)) ≤ B*(s*(A/(2*B))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hs.le) hB.le
    _ = A*s/2 := by field_simp [hB.ne']
    _ < A*s := by nlinarith [mul_pos hA hs]

/-- Strict improvement at the level of the exact continuous moment and the
actual scalar denominator of the two-point witness. q/p=q-1 in the
Hausdorff--Young range. No approximation or finite-grid premise. -/
theorem two_harmonic_strict_moment_candidate (p q : ℝ) (hp : 1 < p) (hq : 2 < q) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1/4 ∧
      cosineMoment (Real.pi/4) (q/2) * (1+s^p)^(q-1) <
        ∫ t, (cosineSquare (Real.pi/4) t)^(q/2) *
          (1+s*(4*cosineSquare (Real.pi/4) t-3))^q ∂circleInterval := by
  let A := q*(q-2)/(q+2)
  let B := (2:ℝ)^(q-1)-1
  have hA : 0 < A := by
    dsimp [A]
    exact div_pos (mul_pos (by linarith : 0 < q) (sub_pos.mpr hq)) (by linarith)
  have hB : 0 < B := by
    dsimp [B]
    have H := Real.rpow_lt_rpow (by norm_num : 0 ≤ (1:ℝ)) (by norm_num : (1:ℝ)<2) (by linarith : 0<q-1)
    simpa [Real.one_rpow, sub_pos] using H
  obtain ⟨s,hs,hs4,hAB⟩ := perturbation_choose_candidate p A B hp hA hB
  have hs1 : s ≤ 1 := hs4.trans (by norm_num)
  have hsp : 0 ≤ s^p := Real.rpow_nonneg hs.le _
  have hsp1 : s^p ≤ 1 := by simpa using Real.rpow_le_rpow hs.le hs1 (by linarith : 0≤p)
  have hd := perturbation_denominator_candidate (s^p) (q-1) hsp hsp1 (by linarith)
  have hm := cosineMoment_pos_candidate (q/2) (by linarith)
  have H := perturbation_integrated_candidate (q/2) s (by linarith) hs.le hs4
  have E : 2*(q/2)*((q/2)-1)/((q/2)+1) = A := by unfold A; field_simp <;> ring
  rw [E,show 2*(q/2)=q by ring] at H
  refine ⟨s,hs,hs4,?_⟩
  calc
    _ ≤ cosineMoment (Real.pi/4) (q/2)*(1+B*s^p) := mul_le_mul_of_nonneg_left hd hm.le
    _ < cosineMoment (Real.pi/4) (q/2)*(1+A*s) := mul_lt_mul_of_pos_left (add_lt_add_left hAB 1) hm
    _ ≤ _ := H

end Hartley
