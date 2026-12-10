import Hartley.CharacterAlgebra
import Mathlib.Topology.ContinuousMap.Weierstrass

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace Hartley

/-- Polynomial calculus on an actual real-valued character polynomial. -/
theorem charPoly_real_eval {d : ℕ} (u : Frequency d → ℝ)
    (hu : CharacterPolynomial d (fun y => (u y : ℂ))) (P : Polynomial ℝ) :
    CharacterPolynomial d (fun y => ((P.eval (u y) : ℝ) : ℂ)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add, Complex.ofReal_add] using CharacterPolynomial.add hp hq
  | monomial n c =>
    have hc : CharacterPolynomial d (fun _ : Frequency d => (c : ℂ)) := by
      simpa [phase, fourierKernel] using (CharacterPolynomial.term (d := d) 0 (c : ℂ))
    simpa only [Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow] using
      charPoly_mul hc (charPoly_pow hu n)

/-- Squared modulus is an exact character polynomial even for complex-valued
lattice coefficients. -/
theorem charPoly_normSq {d : ℕ} {F : Frequency d → ℂ}
    (hF : CharacterPolynomial d F) :
    CharacterPolynomial d (fun y => (Complex.normSq (F y) : ℂ)) := by
  simpa only [Complex.mul_conj] using charPoly_mul hF (charPoly_conj hF)

/-- For finite q the relevant test function can be approximated using scalar
Weierstrass on the compact range of |F|². This avoids postulating multivariate
trigonometric approximation for this specific norm limit. -/
theorem charPoly_normPower_approx {d : ℕ} {F : Frequency d → ℂ}
    (hF : CharacterPolynomial d F) (q : ℝ) (hq : 0 < q) :
    UniformCharacterApprox (fun y => (Real.rpow (Complex.normSq (F y)) (q/2) : ℂ)) := by
  obtain ⟨_,M,hM⟩ := charPoly_continuous_bounded hF
  have hM0 : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0)
  intro ε hε
  have hc : Continuous (fun x : ℝ => Real.rpow x (q/2)) := Real.continuous_rpow_const (by positivity)
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn 0 (M^2)
    (fun x => Real.rpow x (q/2)) hc.continuousOn ε hε
  refine ⟨fun y => ((P.eval (Complex.normSq (F y)) : ℝ) : ℂ),charPoly_real_eval _ (charPoly_normSq hF) P,?_⟩
  intro y
  have hy : Complex.normSq (F y) ∈ Set.Icc 0 (M^2) := by
    refine ⟨Complex.normSq_nonneg _,?_⟩
    rw [← Complex.sq_norm]
    nlinarith [hM y, norm_nonneg (F y), mul_nonneg (sub_nonneg.mpr (hM y)) (add_nonneg hM0 (norm_nonneg (F y)))]
  have H := hP _ hy
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact H.le

/-- General real power moment convergence for actual finite character
polynomials on the original normalized interval and frequency box. -/
theorem charPoly_power_integral_limit {d : ℕ} {F : Frequency d → ℂ}
    (hF : CharacterPolynomial d F) (q : ℝ) (hq : 0 < q) :
    Tendsto (fun N : ℕ => ∫ t, ‖F (curve (N : ℤ) t)‖ ^ q ∂circleInterval) atTop
      (𝓝 (∫ y, ‖F y‖ ^ q ∂freqMeasure d 1)) := by
  obtain ⟨hc,_,_⟩ := charPoly_continuous_bounded hF
  have hc' : Continuous (fun y => (Real.rpow (Complex.normSq (F y)) (q/2) : ℂ)) :=
    Complex.continuous_ofReal.comp ((Real.continuous_rpow_const (by positivity)).comp (Complex.continuous_normSq.comp hc))
  have H := curve_integral_from_uniform_approx _ hc' (charPoly_normPower_approx hF q hq)
  have E (z : ℂ) : Real.rpow (Complex.normSq z) (q/2) = ‖z‖ ^ q := by
    rw [← Complex.sq_norm]
    change (‖z‖ ^ (2 : ℕ)) ^ (q / 2) = ‖z‖ ^ q
    calc
      _ = ‖z‖ ^ ((2 : ℝ) * (q / 2)) := (Real.rpow_natCast_mul (norm_nonneg z) 2 (q / 2)).symm
      _ = _ := by rw [show (2 : ℝ) * (q / 2) = q by ring]
  simp_rw [E, integral_complex_ofReal] at H
  simpa only [Function.comp_def, Complex.ofReal_re] using (Complex.continuous_re.continuousAt.tendsto.comp H)

/-- An actual eLpNorm formula in terms of a finite real integral, valid for
bounded continuous complex functions and finite positive exponent. -/
theorem bounded_eLpNorm_formula {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (F : X → ℂ) (hF : Continuous F) (M : ℝ) (_hM : 0 ≤ M) (hb : ∀ x, ‖F x‖ ≤ M)
    (q : ℝ≥0∞) (hq : q ≠ 0) (ht : q ≠ ⊤) :
    eLpNorm F q μ = (ENNReal.ofReal (∫ x, ‖F x‖ ^ q.toReal ∂μ)) ^ (1/q.toReal) := by
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq ht
  have hc : Continuous (fun x => ‖F x‖ ^ q.toReal) := (Real.continuous_rpow_const hqr.le).comp hF.norm
  have hi : Integrable (fun x => ‖F x‖ ^ q.toReal) μ := by
    apply Integrable.of_bound hc.aestronglyMeasurable (M ^ q.toReal)
    exact Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ]
      exact Real.rpow_le_rpow (norm_nonneg _) (hb x) hqr.le)
  rw [eLpNorm_eq_eLpNorm' hq ht]
  unfold eLpNorm'
  simp_rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqr.le]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun x => Real.rpow_nonneg (norm_nonneg _) _))]

/-- The finite-exponent compression norm limit for any finite character
polynomial. The endpoint q=∞ is deliberately not covered. -/
theorem charPoly_norm_limit {d : ℕ} {F : Frequency d → ℂ}
    (hF : CharacterPolynomial d F) (q : ℝ≥0∞) (hq : q ≠ 0) (ht : q ≠ ⊤) :
    Tendsto (fun N : ℕ => eLpNorm (fun t => F (curve (N : ℤ) t)) q circleInterval) atTop
      (𝓝 (freqNorm 1 q F)) := by
  letI : IsFiniteMeasure circleInterval := ⟨by rw [circleInterval_mass]; exact ENNReal.one_lt_top⟩
  letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  obtain ⟨hc,M,hM⟩ := charPoly_continuous_bounded hF
  have hM0 : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0)
  have H (N : ℕ) : Continuous (fun t => F (curve (N : ℤ) t)) := by
    apply hc.comp
    unfold curve
    fun_prop
  have E (N : ℕ) := bounded_eLpNorm_formula (μ := circleInterval)
    (fun t => F (curve (N : ℤ) t)) (H N) M hM0 (fun t => hM _) q hq ht
  have E' := bounded_eLpNorm_formula (μ := freqMeasure d 1) F hc M hM0 hM q hq ht
  simp_rw [E, freqNorm, E']
  exact (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (charPoly_power_integral_limit hF q.toReal (ENNReal.toReal_pos hq ht))))

/-- Transfer the restriction norm to the actual one-dimensional frequency
measure using its coordinate marginal; no cyclic-grid approximation. -/
theorem compressed_norm_eventual {d : ℕ} (f : FinSeq d) (hf : f ≠ 0) (q : ℝ≥0∞) :
    ∀ᶠ N : ℕ in atTop,
      freqNorm 1 q (jointHartley 1 (transformPush (encodeOne (N : ℤ)) f)) =
        eLpNorm (fun t => jointHartley 1 f (curve (N : ℤ) t)) q circleInterval := by
  obtain ⟨B,hB⟩ := compression_finsupp_actual f hf
  filter_upwards [eventually_ge_atTop B] with N hN
  let G : ℝ → ℂ := fun t => jointHartley 1 f (curve (N : ℤ) t)
  have H : jointHartley 1 (transformPush (encodeOne (N : ℤ)) f) = G ∘ (fun y : Frequency 1 => y 0) := by
    funext y
    have E : (fun _ : Fin 1 => y 0) = y := by
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      simp [hj]
    simpa only [G,Function.comp_apply,E] using (hB N hN).2.2 (y 0)
  have cG : Continuous G := by
    apply (charPoly_continuous_bounded (charPoly_joint f)).1.comp
    unfold curve
    fun_prop
  rw [H,freqNorm]
  have E := eLpNorm_map_measure (p := q) (μ := freqMeasure 1 1) cG.aestronglyMeasurable
    ((measurable_pi_apply (0 : Fin 1)).aemeasurable)
  rw [freqMeasure_eval (0 : Fin 1)] at E
  exact E.symm

/-- Candidate closing the finite-q clause of the manuscript's compression
result for the actual g_N in the one-dimensional FinSeq space. -/
theorem compression_norm_finite_candidate {d : ℕ} (f : FinSeq d) (hf : f ≠ 0)
    (q : ℝ≥0∞) (hq : q ≠ 0) (ht : q ≠ ⊤) :
    Tendsto (fun N : ℕ => freqNorm 1 q (jointHartley 1 (transformPush (encodeOne (N : ℤ)) f))) atTop
      (𝓝 (freqNorm 1 q (jointHartley 1 f))) := by
  apply (charPoly_norm_limit (charPoly_joint f) q hq ht).congr'
  filter_upwards [compressed_norm_eventual f hf q] with N hN
  exact hN.symm

/-- Exact joint sharp constant equality at any conjugate exponent that is
nonzero and finite. The p=1 endpoint still needs a separate proof. -/
theorem joint_dimension_finite_conjugate_candidate (d : ℕ) (h : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (hq : Targets.conjExp p ≠ 0) (ht : Targets.conjExp p ≠ ⊤) :
    Targets.C (@jointHartley (d+1)) h p = Targets.C (@jointHartley 1) 1 p := by
  apply le_antisymm _ (joint_constant_reverse_weighted d h hh p hp hp2)
  rw [(scaling_candidate (d+1) h p (by omega) hh hp hp2).2.1]
  exact joint_constant_unit_forward d p (ne_of_gt (zero_lt_one.trans_le hp))
    (fun f hf => compression_norm_finite_candidate f hf _ hq ht)

/-- All interior Hausdorff–Young exponents, including p=2. -/
theorem joint_dimension_interior_candidate (d : ℕ) (h : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) (hp : 1 < p) (hp2 : p ≤ 2) :
    Targets.C (@jointHartley (d+1)) h p = Targets.C (@jointHartley 1) 1 p := by
  have hi : p⁻¹ < 1 := by simpa using (ENNReal.inv_lt_inv.mpr hp)
  have hz : (1 : ℝ≥0∞) - p⁻¹ ≠ 0 := ne_of_gt (tsub_pos_of_lt hi)
  have htop : (1 : ℝ≥0∞) - p⁻¹ ≠ ⊤ := ne_of_lt (tsub_le_self.trans_lt ENNReal.one_lt_top)
  apply joint_dimension_finite_conjugate_candidate d h hh p hp.le hp2
  · simp [Targets.conjExp, htop]
  · simp [Targets.conjExp, hz]

end Hartley
