import Hartley.HYEndpoints

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace Hartley

/-- Extend a continuous scalar test of the squared modulus by polynomial
approximation on its bounded range. This includes clipped positive parts. -/
theorem charPoly_continuous_scalar_approx {d : ℕ} {F : Frequency d → ℂ}
    (hF : CharacterPolynomial d F) (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    UniformCharacterApprox (fun y => (ψ (Complex.normSq (F y)) : ℂ)) := by
  obtain ⟨_,M,hM⟩ := charPoly_continuous_bounded hF
  intro ε hε
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn 0 (M^2) ψ hψ.continuousOn ε hε
  refine ⟨fun y => ((P.eval (Complex.normSq (F y)) : ℝ) : ℂ), charPoly_real_eval _ (charPoly_normSq hF) P, ?_⟩
  intro y
  have H : Complex.normSq (F y) ∈ Set.Icc 0 (M^2) := by
    refine ⟨Complex.normSq_nonneg _,?_⟩
    rw [← Complex.sq_norm]
    have H := hM y
    nlinarith [norm_nonneg (F y), mul_nonneg (sub_nonneg.mpr H) (add_nonneg (norm_nonneg (F y)) ((norm_nonneg (F y)).trans H))]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact (hP _ H).le

/-- Shift by a whole integer vector of periods, with exact integer arithmetic. -/
theorem charPoly_integer_period {d : ℕ} {F : Frequency d → ℂ} (hF : CharacterPolynomial d F)
    (y : Frequency d) (k : Lattice d) : F (fun j => y j + (k j : ℝ)*(2*Real.pi)) = F y := by
  induction hF with
  | zero => rfl
  | term n c =>
    have E : phase 1 n (fun j => y j + (k j : ℝ)*(2*Real.pi)) =
        phase 1 n y + ((∑ j, n j*k j : ℤ) : ℝ)*(2*Real.pi) := by
      simp only [phase, one_mul, mul_add, Finset.sum_add_distrib, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      ring
    change c * fourierKernel (phase 1 n (fun j => y j + (k j : ℝ)*(2*Real.pi))) =
      c * fourierKernel (phase 1 n y)
    rw [E, fourierKernel_period_shift]
  | add hG hH ihG ihH => simp only [ihG, ihH]

/-- Every physical frequency is a point of the closed box modulo full periods. -/
theorem wrap_unit_box {d : ℕ} (y : Frequency d) :
    ∃ z ∈ box d 1, ∃ k : Lattice d, y = fun j => z j + (k j : ℝ)*(2*Real.pi) := by
  let k : Lattice d := fun j => ⌊(y j+Real.pi)/(2*Real.pi)⌋
  let z : Frequency d := fun j => y j-(k j : ℝ)*(2*Real.pi)
  refine ⟨z, ?_, k, ?_⟩
  · change (fun _ => -Real.pi / 1) ≤ z ∧ z ≤ (fun _ => Real.pi / 1)
    constructor <;> intro j
    · have H := Int.floor_le ((y j+Real.pi)/(2*Real.pi))
      have H' := (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).mp H
      dsimp [z,k]
      linarith
    · have H := Int.lt_floor_add_one ((y j+Real.pi)/(2*Real.pi))
      have H' := (div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mp H
      dsimp [z,k]
      linarith
  · funext j
    dsimp [z]
    ring

/-- The open-box estimate extends to the boundary by continuity along radial
segments. It therefore does not assume that a pointwise maximum is an ess sup. -/
theorem freq_top_ge_closed_box {d : ℕ} (F : Frequency d → ℂ) (hc : Continuous F)
    (y : Frequency d) (hy : y ∈ box d 1) : ENNReal.ofReal ‖F y‖ ≤ freqNorm 1 ⊤ F := by
  let S : Set ℝ := {t | ENNReal.ofReal ‖F (fun j => t*y j)‖ ≤ freqNorm 1 ⊤ F}
  have hS : IsClosed S := by
    apply isClosed_le _ continuous_const
    exact ENNReal.continuous_ofReal.comp (hc.comp (by fun_prop)).norm
  have H : Set.Ioo (0 : ℝ) 1 ⊆ S := by
    intro t ht
    apply freq_top_ge_open F hc _ (openUnitBox_open d) (openUnitBox_subset d)
    simp only [openUnitBox, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioo]
    intro j
    have hl : -Real.pi ≤ y j := by simpa [box] using hy.1 j
    have hu : y j ≤ Real.pi := by simpa [box] using hy.2 j
    constructor
    · calc
        -Real.pi < t * (-Real.pi) := by nlinarith [mul_pos (sub_pos.mpr ht.2) Real.pi_pos]
        _ ≤ t*y j := mul_le_mul_of_nonneg_left hl ht.1.le
    · calc
        t*y j ≤ t*Real.pi := mul_le_mul_of_nonneg_left hu ht.1.le
        _ < Real.pi := by nlinarith [mul_pos (sub_pos.mpr ht.2) Real.pi_pos]
  have H' := closure_minimal H hS
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at H'
  have J : (1 : ℝ) ∈ S := H' (by norm_num)
  simpa [S] using J

theorem charPoly_top_global {d : ℕ} {F : Frequency d → ℂ} (hF : CharacterPolynomial d F) (y : Frequency d) :
    ENNReal.ofReal ‖F y‖ ≤ freqNorm 1 ⊤ F := by
  obtain ⟨z,hz,k,hk⟩ := wrap_unit_box y
  rw [hk, charPoly_integer_period hF]
  exact freq_top_ge_closed_box F (charPoly_continuous_bounded hF).1 z hz

/-- Positive-part test for the essential supremum, on an arbitrary finite
measure. A strictly smaller threshold has a strictly positive clipped integral. -/
theorem clipped_integral_positive {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (F : X → ℂ) (hc : Continuous F) (M : ℝ) (hb : ∀ x, ‖F x‖ ≤ M)
    (r : ℝ) (hr : 0 ≤ r) (hlt : ENNReal.ofReal r < eLpNorm F ⊤ μ) :
    0 < ∫ x, max (Complex.normSq (F x)-r^2) 0 ∂μ := by
  let G : X → ℝ := fun x => max (Complex.normSq (F x)-r^2) 0
  have hG : Continuous G := ((Complex.continuous_normSq.comp hc).sub continuous_const).max continuous_const
  have hnon : ∀ x, 0 ≤ G x := fun x => le_max_right _ _
  have hi : Integrable G μ := by
    apply Integrable.of_bound hG.aestronglyMeasurable (M^2)
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hnon x)]
    unfold G
    apply max_le
    · rw [← Complex.sq_norm]
      nlinarith [hb x,norm_nonneg (F x),mul_nonneg (sub_nonneg.mpr (hb x)) (add_nonneg ((norm_nonneg (F x)).trans (hb x)) (norm_nonneg (F x)))]
    · positivity
  by_contra! h
  have hz : (∫ x, G x ∂μ) = 0 := le_antisymm h (integral_nonneg hnon)
  have hae : G =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnon) hi).mp hz
  have hn : ∀ᵐ x ∂μ, ‖F x‖ ≤ r := by
    filter_upwards [hae] with x hx
    have H : Complex.normSq (F x)-r^2 ≤ 0 := (le_max_left _ _).trans_eq hx
    rw [← Complex.sq_norm] at H
    nlinarith [norm_nonneg (F x), hr]
  rw [eLpNorm_exponent_top] at hlt
  exact (not_lt_of_ge (eLpNormEssSup_le_of_ae_bound hn)) hlt

/-- General compression at infinity. The lower estimate uses the clipped
moment limit, not an interchange of q→∞ and N→∞. -/
theorem charPoly_top_limit {d : ℕ} {F : Frequency d → ℂ} (hF : CharacterPolynomial d F) :
    Tendsto (fun N : ℕ => eLpNorm (fun t => F (curve (N : ℤ) t)) ⊤ circleInterval) atTop
      (𝓝 (freqNorm 1 ⊤ F)) := by
  letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  obtain ⟨hc,M,hM⟩ := charPoly_continuous_bounded hF
  let L := freqNorm 1 ⊤ F
  have hup (N : ℕ) : eLpNorm (fun t => F (curve (N : ℤ) t)) ⊤ circleInterval ≤ L := by
    rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    exact Eventually.of_forall (fun t => by simpa only [← ofReal_norm_eq_enorm] using charPoly_top_global hF (curve (N : ℤ) t))
  apply tendsto_order.2
  constructor
  · intro a ha
    have hat : a ≠ ⊤ := ne_of_lt (ha.trans_le le_top)
    let r := a.toReal
    have hr : 0 ≤ r := ENNReal.toReal_nonneg
    have he : ENNReal.ofReal r = a := ENNReal.ofReal_toReal hat
    let ψ : ℝ → ℝ := fun x => max (x-r^2) 0
    have hψ : Continuous ψ := (continuous_id.sub continuous_const).max continuous_const
    have hG : Continuous (fun y => (ψ (Complex.normSq (F y)) : ℂ)) :=
      Complex.continuous_ofReal.comp (hψ.comp (Complex.continuous_normSq.comp hc))
    have H := curve_integral_from_uniform_approx _ hG (charPoly_continuous_scalar_approx hF ψ hψ)
    simp_rw [integral_complex_ofReal] at H
    have Hreal := Complex.continuous_re.continuousAt.tendsto.comp H
    have Hlim : Tendsto (fun N : ℕ => ∫ t, ψ (Complex.normSq (F (curve (N : ℤ) t))) ∂circleInterval) atTop
      (𝓝 (∫ y, ψ (Complex.normSq (F y)) ∂freqMeasure d 1)) := by simpa only [Function.comp_def,Complex.ofReal_re] using Hreal
    have Hpos : 0 < ∫ y, ψ (Complex.normSq (F y)) ∂freqMeasure d 1 :=
      clipped_integral_positive F hc M hM r hr (by simpa [he,L,freqNorm] using ha)
    filter_upwards [(tendsto_order.1 Hlim).1 0 Hpos] with N hN
    by_contra! hn
    have hae := ae_le_eLpNormEssSup (μ := circleInterval) (f := fun t => F (curve (N : ℤ) t))
    have hz : (fun t => ψ (Complex.normSq (F (curve (N : ℤ) t)))) =ᵐ[circleInterval] 0 := by
      filter_upwards [hae] with t ht
      have HH : (‖F (curve (N : ℤ) t)‖ₑ : ℝ≥0∞) ≤ a := ht.trans (by simpa [eLpNorm_exponent_top] using hn)
      have HH' : ENNReal.ofReal ‖F (curve (N : ℤ) t)‖ ≤ a := by
        rw [ofReal_norm_eq_enorm]
        exact HH
      have Hnorm : ‖F (curve (N : ℤ) t)‖ ≤ r :=
        (ENNReal.ofReal_le_ofReal_iff hr).mp (by rw [he]; exact HH')
      change max (Complex.normSq (F (curve (N : ℤ) t))-r^2) 0 = 0
      rw [← Complex.sq_norm, max_eq_right]
      nlinarith [norm_nonneg (F (curve (N : ℤ) t)), hr]
    have hzint : (∫ t, ψ (Complex.normSq (F (curve (N : ℤ) t))) ∂circleInterval) = 0 := by
      calc
        _ = ∫ t, (0 : ℝ) ∂circleInterval := integral_congr_ae hz
        _ = 0 := integral_zero _ _
    rw [hzint] at hN
    exact (lt_irrefl (0 : ℝ)) hN
  · intro a ha
    exact Eventually.of_forall (fun N => (hup N).trans_lt ha)

/-- Actual compression limit at q=∞, in the paper's original norm. -/
theorem compression_norm_top_candidate {d : ℕ} (f : FinSeq d) (hf : f ≠ 0) :
    Tendsto (fun N : ℕ => freqNorm 1 ⊤ (jointHartley 1 (transformPush (encodeOne (N : ℤ)) f))) atTop
      (𝓝 (freqNorm 1 ⊤ (jointHartley 1 f))) := by
  apply (charPoly_top_limit (charPoly_joint f)).congr'
  filter_upwards [compressed_norm_eventual f hf ⊤] with N hN
  exact hN.symm

/-- All positive q, including infinity; the zero input is treated separately
in the manuscript's norm-preservation statement. -/
theorem compression_norm_all_candidate {d : ℕ} (f : FinSeq d) (hf : f ≠ 0) (q : ℝ≥0∞) (hq : q ≠ 0) :
    Tendsto (fun N : ℕ => freqNorm 1 q (jointHartley 1 (transformPush (encodeOne (N : ℤ)) f))) atTop
      (𝓝 (freqNorm 1 q (jointHartley 1 f))) := by
  by_cases ht : q = ⊤
  · subst q; exact compression_norm_top_candidate f hf
  · exact compression_norm_finite_candidate f hf q hq ht

/-- The complete frequency-compression statement on the original finite
sequence and frequency norms. General continuous test-function density is
not required by this particular statement. -/
def Targets.FrequencyCompressionNorms : Prop := ∀ (d : ℕ) (f : FinSeq d), 0 < d →
  (∃ B : ℕ, ∀ N ≥ B, Set.InjOn (encodeOne (N : ℤ)) (↑f.support : Set (Lattice d)) ∧
    (∀ p : ℝ≥0∞, 1 ≤ p → seqNorm 1 p (transformPush (encodeOne (N : ℤ)) f) = seqNorm 1 p f) ∧
    (∀ t : ℝ, jointHartley 1 (transformPush (encodeOne (N : ℤ)) f) (fun _ => t) = jointHartley 1 f (curve (N : ℤ) t))) ∧
  (∀ q : ℝ≥0∞, 1 ≤ q → Tendsto (fun N : ℕ => freqNorm 1 q (jointHartley 1 (transformPush (encodeOne (N : ℤ)) f))) atTop
    (𝓝 (freqNorm 1 q (jointHartley 1 f))))

theorem transformPush_zero {d e : ℕ} (E : Lattice d → Lattice e) : transformPush E (0 : FinSeq d) = 0 := by
  classical
  ext k
  simp [transformPush_apply, atomicPush]

theorem frequencyCompressionNorms_candidate : Targets.FrequencyCompressionNorms := by
  intro d f hd
  constructor
  · obtain ⟨B,hB⟩ := encodeOne_eventually_injective f.support
    refine ⟨B,fun N hN => ⟨hB N hN, ?_, ?_⟩⟩
    · intro p hp
      exact transformPush_norm _ f p (ne_of_gt (zero_lt_one.trans_le hp)) (hB N hN)
    · intro t
      exact transformPush_joint _ f (hB N hN) _ _ (fun n _ => encodeOne_phase _ n t)
  · intro q hq
    by_cases hf : f = 0
    · subst f
      have Hzero (e : ℕ) : jointHartley 1 (0 : Seq e) = 0 := by
        funext y
        simp [jointHartley]
      have Hnormzero (e : ℕ) : freqNorm 1 q (jointHartley 1 ((0 : FinSeq e) : Seq e)) = 0 := by
        change freqNorm 1 q (jointHartley 1 (0 : Seq e)) = 0
        rw [Hzero, freqNorm, eLpNorm_zero]
      simpa only [transformPush_zero, Hnormzero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
    · exact compression_norm_all_candidate f hf q (ne_of_gt (zero_lt_one.trans_le hq))

end Hartley
