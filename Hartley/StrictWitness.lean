import Hartley.StrictMoment

open MeasureTheory Filter
open scoped BigOperators ENNReal
namespace Hartley

noncomputable def perturbWitness (s : ℝ) : FinSeq 1 :=
  Finsupp.single witnessPos 1 - Finsupp.single witnessNeg (s : ℂ)

theorem perturbWitness_nonzero (s : ℝ) : perturbWitness s ≠ 0 := by
  intro h
  have H := congrArg (fun f : FinSeq 1 => f witnessPos) h
  simp [perturbWitness,witness_indices_ne] at H

theorem perturbWitness_supported (s : ℝ) (n : Lattice 1)
    (hn : n ∉ ({witnessPos,witnessNeg} : Finset (Lattice 1))) : perturbWitness s n = 0 := by
  classical
  have h1 : n ≠ witnessPos := fun h => hn (by simp [h])
  have h2 : n ≠ witnessNeg := fun h => hn (by simp [h])
  simp [perturbWitness,h1,h2]

theorem perturbWitness_transform (s : ℝ) (y : Frequency 1) :
    jointHartley 1 (perturbWitness s) y = ((cas (y 0)-s*cas (-3*y 0) : ℝ) : ℂ) := by
  classical
  unfold jointHartley
  simp only [Complex.ofReal_one,one_pow,one_mul]
  rw [tsum_eq_sum (s := ({witnessPos,witnessNeg} : Finset (Lattice 1)))]
  · simp [perturbWitness,Finsupp.single_apply,witness_indices_ne,Ne.symm witness_indices_ne,phase,witnessPos,witnessNeg]
    ring
  · intro n hn; rw [perturbWitness_supported s n hn,zero_mul]

theorem perturbWitness_zero : perturbWitness 0 = Finsupp.single witnessPos 1 := by simp [perturbWitness]

/-- The paper's exact sequence denominator for every finite positive p. -/
theorem perturbWitness_seqNorm (s : ℝ) (hs : 0 ≤ s) (p : ℝ≥0∞) (hp : p ≠ 0) (ht : p ≠ ⊤) :
    seqNorm 1 p (perturbWitness s) = ENNReal.ofReal ((1+s^p.toReal)^(1/p.toReal)) := by
  classical
  rw [seqNorm_finite_real ({witnessPos,witnessNeg} : Finset (Lattice 1)) _ p hp ht (perturbWitness_supported s)]
  rw [Finset.sum_insert (by simp [witness_indices_ne]),Finset.sum_singleton]
  simp [perturbWitness,witness_indices_ne,Ne.symm witness_indices_ne,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,Real.one_rpow]

/-- Exact normalized cosine identity. The third harmonic has the negative
sign because the second lattice point is -3. -/
theorem cas_two_harmonic_factor (s t : ℝ) :
    cas t-s*cas (-3*t) = Real.sqrt 2 * Real.cos (t-Real.pi/4) *
      (1+s*(4*cosineSquare (Real.pi/4) t-3)) := by
  have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : cas t = Real.sqrt 2 * Real.cos (t-Real.pi/4) := by
    rw [cas,Real.cos_sub,Real.cos_pi_div_four,Real.sin_pi_div_four]
    nlinarith [congrArg (fun z : ℝ => z*Real.cos t) h2,congrArg (fun z : ℝ => z*Real.sin t) h2]
  have h3 : cas (-3*t) = -(Real.sqrt 2 * Real.cos (3*(t-Real.pi/4))) := by
    have E : 3*(t-Real.pi/4) = 3*t-3*Real.pi/4 := by ring
    rw [E,Real.cos_sub,cas,show -3*t = -(3*t) by ring,Real.cos_neg,Real.sin_neg]
    have hc : Real.cos (3*Real.pi/4) = -(Real.sqrt 2/2) := by
      rw [show 3*Real.pi/4 = Real.pi-Real.pi/4 by ring,Real.cos_pi_sub,Real.cos_pi_div_four]
    have hs : Real.sin (3*Real.pi/4) = Real.sqrt 2/2 := by
      rw [show 3*Real.pi/4 = Real.pi-Real.pi/4 by ring,Real.sin_pi_sub,Real.sin_pi_div_four]
    rw [hc,hs]
    nlinarith [congrArg (fun z : ℝ => z*Real.cos (3*t)) h2,congrArg (fun z : ℝ => z*Real.sin (3*t)) h2]
  rw [h1,h3,Real.cos_three_mul,cosineSquare]
  ring

/-- Frequency q-moment for the actual witness, not merely its sampled
cosine model. Uses the normalized continuous coordinate marginal. -/
theorem perturbWitness_freqPower_candidate (s : ℝ) (hs : 0 ≤ s) (hs4 : s ≤ 1/4)
    (q : ℝ≥0∞) (hq : 0 < q) (hqt : q ≠ ⊤) :
    (freqNorm 1 q (jointHartley 1 (perturbWitness s)))^q.toReal =
      ENNReal.ofReal ((Real.sqrt 2)^q.toReal * ∫ t,
        (cosineSquare (Real.pi/4) t)^(q.toReal/2)*
        (1+s*(4*cosineSquare (Real.pi/4) t-3))^q.toReal ∂circleInterval) := by
  let F := jointHartley 1 (perturbWitness s)
  let G : ℝ → ℝ := fun t => (cosineSquare (Real.pi/4) t)^(q.toReal/2)*
        (1+s*(4*cosineSquare (Real.pi/4) t-3))^q.toReal
  have hq0 : q ≠ 0 := ne_of_gt hq
  have Q : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  letI : IsFiniteMeasure (freqMeasure 1 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  obtain ⟨hc,M,hM⟩ := charPoly_continuous_bounded (charPoly_joint (perturbWitness s))
  have hM0 : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0)
  have hG : Continuous G := by
    have hX := cosineSquare_continuous (Real.pi/4)
    have hlin : Continuous (fun t => 1+s*(4*cosineSquare (Real.pi/4) t-3)) := by
      fun_prop
    exact ((Real.continuous_rpow_const (by linarith : 0 ≤ q.toReal/2)).comp hX).mul
      ((Real.continuous_rpow_const Q.le).comp hlin)
  have E : (fun y : Frequency 1 => ‖F y‖^q.toReal) = fun y => (Real.sqrt 2)^q.toReal * G (y 0) := by
    funext y
    let t := y 0
    let X := cosineSquare (Real.pi/4) t
    have hX := cosineSquare_bounds (Real.pi/4) t
    have hfac : 0 ≤ 1+s*(4*X-3) := by nlinarith [mul_nonneg hs hX.1]
    rw [show F y = ((cas t-s*cas (-3*t) : ℝ) : ℂ) from perturbWitness_transform s y,
      cas_two_harmonic_factor,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg 2),abs_of_nonneg hfac,
      Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg 2) (abs_nonneg _)) hfac,
      Real.mul_rpow (Real.sqrt_nonneg 2) (abs_nonneg _)]
    have HA : |Real.cos (t-Real.pi/4)|^q.toReal = X^(q.toReal/2) := by
      dsimp [X,cosineSquare]
      rw [← sq_abs,← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg _)]
      congr 1
      push_cast
      ring
    rw [HA]
    simp only [G,t,X]
    ring
  change (eLpNorm F q (freqMeasure 1 1))^q.toReal = _
  rw [bounded_eLpNorm_formula F hc M hM0 hM q hq0 hqt,← ENNReal.rpow_mul,
    show 1/q.toReal*q.toReal=1 by field_simp [Q.ne'],ENNReal.rpow_one,E,integral_const_mul,
    ← integral_map (measurable_pi_apply (0 : Fin 1)).aemeasurable hG.aestronglyMeasurable,freqMeasure_eval (0 : Fin 1)]

/-- Interior conjugate exponent facts used in the norm-ratio comparison. -/
theorem interior_conjugate_candidate (p : ℝ≥0∞) (hp : 1 < p) (hp2 : p < 2) :
    let q := Targets.conjExp p
    2 < q ∧ q ≠ ⊤ ∧ 1 < p.toReal ∧ 2 < q.toReal ∧ q.toReal/p.toReal = q.toReal-1 := by
  let q := Targets.conjExp p
  have hpt : p ≠ ⊤ := ne_of_lt (hp2.trans (by norm_num : (2 : ℝ≥0∞) < ⊤))
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans hp)
  have hpi : p⁻¹ < 1 := by simpa using ENNReal.inv_lt_inv.mpr hp
  have hp2i : (2 : ℝ≥0∞)⁻¹ < p⁻¹ := ENNReal.inv_lt_inv.mpr hp2
  have hz : (1:ℝ≥0∞)-p⁻¹ ≠ 0 := ne_of_gt (tsub_pos_of_lt hpi)
  have hqt : q ≠ ⊤ := by simp [q,Targets.conjExp,hz]
  have hq : 2 < q := by
    have H : 1-p⁻¹ < (2 : ℝ≥0∞)⁻¹ := by
      have E : 1-(2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by norm_num
      rw [← E]
      apply lt_of_not_ge
      intro hn
      have ha : (1 - (2 : ℝ≥0∞)⁻¹) ≠ ⊤ :=
        ne_of_lt (tsub_le_self.trans_lt ENNReal.one_lt_top)
      have hb : (2 : ℝ≥0∞)⁻¹ ≤ 1 := hp2i.le.trans hpi.le
      have H1 : (1 - (2 : ℝ≥0∞)⁻¹) + (2 : ℝ≥0∞)⁻¹ <
          (1 - (2 : ℝ≥0∞)⁻¹) + p⁻¹ :=
        ENNReal.add_lt_add_left ha hp2i
      have H2 : (1 - (2 : ℝ≥0∞)⁻¹) + p⁻¹ ≤ (1 - p⁻¹) + p⁻¹ :=
        add_le_add_right hn _
      rw [tsub_add_cancel_of_le hb] at H1
      rw [tsub_add_cancel_of_le hpi.le] at H2
      exact (not_lt_of_ge H2) H1
    simpa [q,Targets.conjExp] using ENNReal.inv_lt_inv.mpr H
  have P : 1 < p.toReal := by
    have H : (1:ℝ≥0∞).toReal < p.toReal := ENNReal.toReal_strict_mono hpt hp
    simpa using H
  have Q : 2 < q.toReal := by
    have H : (2:ℝ≥0∞).toReal < q.toReal := ENNReal.toReal_strict_mono hqt hq
    simpa using H
  have H : 1/p.toReal+1/q.toReal=1 := by
    simpa only [Targets.reciprocal, one_div, ENNReal.toReal_inv] using
      (reciprocal_conjugate_sum p hp.le)
  refine ⟨hq,hqt,P,Q,?_⟩
  have hpR : p.toReal ≠ 0 := by linarith
  have hqR : q.toReal ≠ 0 := by linarith
  field_simp [hpR,hqR] at H ⊢
  nlinarith [H]

/-- Actual optimal-ratio strict improvement over the point at +1. This
is the substantive one-dimensional part of cor:HY-dichotomy(i). The
identification with the printed unshifted cosine mean is a separate step. -/
theorem strict_point_ratio_candidate (p : ℝ≥0∞) (hp : 1 < p) (hp2 : p < 2) :
    freqNorm 1 (Targets.conjExp p) (jointHartley 1 (perturbWitness 0)) < Targets.C (@jointHartley 1) 1 p := by
  let q := Targets.conjExp p
  obtain ⟨hq,hqt,P,Q,hqp⟩ := interior_conjugate_candidate p hp hp2
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans hp)
  have hpt : p ≠ ⊤ := ne_of_lt (hp2.trans (by norm_num : (2 : ℝ≥0∞) < ⊤))
  obtain ⟨s,hs,hs4,H⟩ := two_harmonic_strict_moment_candidate p.toReal q.toReal P Q
  let U := freqNorm 1 q (jointHartley 1 (perturbWitness 0))
  let V := freqNorm 1 q (jointHartley 1 (perturbWitness s))
  let D := seqNorm 1 p (perturbWitness s)
  have hqpos : 0 < q := (zero_le (2 : ℝ≥0∞)).trans_lt hq
  have HU := perturbWitness_freqPower_candidate 0 (by norm_num) (by norm_num) q hqpos hqt
  simp only [zero_mul,add_zero,Real.one_rpow,mul_one] at HU
  have HV := perturbWitness_freqPower_candidate s hs.le hs4 q hqpos hqt
  have HD : D^q.toReal = ENNReal.ofReal ((1+s^p.toReal)^(q.toReal-1)) := by
    unfold D
    rw [perturbWitness_seqNorm s hs.le p hp0 hpt,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith),
      ← Real.rpow_mul (by positivity),show 1/p.toReal*q.toReal=q.toReal-1 by rw [one_div,mul_comm,← div_eq_mul_inv,hqp]]
  have Hpow : U^q.toReal * D^q.toReal < V^q.toReal := by
    change U^q.toReal = ENNReal.ofReal
      ((Real.sqrt 2)^q.toReal * cosineMoment (Real.pi/4) (q.toReal/2)) at HU
    change V^q.toReal = _ at HV
    have hm : 0 ≤ (Real.sqrt 2)^q.toReal * cosineMoment (Real.pi/4) (q.toReal/2) :=
      mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (cosineMoment_pos_candidate _ (by linarith)).le
    rw [HU,HD,HV,← ENNReal.ofReal_mul hm]
    have Hreal : (Real.sqrt 2)^q.toReal * cosineMoment (Real.pi/4) (q.toReal/2) * (1+s^p.toReal)^(q.toReal-1) <
        (Real.sqrt 2)^q.toReal * (∫ t, (cosineSquare (Real.pi/4) t)^(q.toReal/2)*(1+s*(4*cosineSquare (Real.pi/4) t-3))^q.toReal ∂circleInterval) := by
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left H (Real.rpow_pos_of_pos (Real.sqrt_pos.2 (by norm_num)) _)
    have hL : 0 ≤ (Real.sqrt 2)^q.toReal * cosineMoment (Real.pi/4) (q.toReal/2) * (1+s^p.toReal)^(q.toReal-1) := by
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (cosineMoment_pos_candidate _ (by linarith)).le) (Real.rpow_nonneg (by positivity) _)
    exact (ENNReal.ofReal_lt_ofReal_iff (hL.trans_lt Hreal)).2 Hreal
  have hUD : U*D < V := by
    have H : (U*D)^q.toReal < V^q.toReal := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ q.toReal)]
      exact Hpow
    exact (ENNReal.rpow_lt_rpow_iff (by linarith : 0 < q.toReal)).mp H
  have hD0 : D ≠ 0 := seqNorm_ne_zero_of_ne_zero 1 (by norm_num) p hp0 _ (by
    intro E; apply perturbWitness_nonzero s; ext n; exact congrFun E n)
  have hDt : D ≠ ⊤ := (finsupp_seqMem 1 (by norm_num) p hp0 (perturbWitness s)).2.ne
  have Hratio : U < V/D := (ENNReal.lt_div_iff_mul_lt (Or.inl hD0) (Or.inl hDt)).2 hUD
  exact Hratio.trans_le (le_iSup (fun f : {f : FinSeq 1 // f ≠ 0} =>
    freqNorm 1 q (jointHartley 1 f.val)/seqNorm 1 p f.val) ⟨perturbWitness s,perturbWitness_nonzero s⟩)

end Hartley
