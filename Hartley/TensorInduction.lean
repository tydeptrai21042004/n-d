import Hartley.CoordinateSlices

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace Hartley

/-! V23: normalized product measure and the actual coordinate induction.
All proofs are source candidates until checked by the pinned Lean toolchain. -/

/-- The unit-spacing box measure is precisely the product of the normalized
one-dimensional interval measures. -/
theorem unit_freq_pi_candidate (d : ℕ) :
    freqMeasure d 1 = Measure.pi (fun _ : Fin d => circleInterval) := by
  classical
  letI : IsFiniteMeasure circleInterval := ⟨by rw [circleInterval_mass]; exact ENNReal.one_lt_top⟩
  have Hbox : box d 1 = Set.univ.pi (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi) := by
    ext y; simp [box, Set.mem_Icc, Pi.le_def]
  have Hr : (volume : Measure (Frequency d)).restrict (box d 1) =
      Measure.pi (fun _ : Fin d => rawCircle) := by
    rw [Hbox]
    exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) _
  letI : SigmaFinite rawCircle := by
    unfold rawCircle
    infer_instance
  symm
  apply Measure.pi_eq
  intro s hs
  unfold freqMeasure
  rw [Hr, Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [circleInterval, rawCircle, Measure.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ (2 * Real.pi)⁻¹), inv_pow]

/-- Splitting the first coordinate preserves the actual frequency measure. -/
theorem freq_cons_preserving_candidate (d : ℕ) :
    MeasurePreserving (fun z : ℝ × Frequency d => Fin.cons z.1 z.2)
      (circleInterval.prod (freqMeasure d 1)) (freqMeasure (d+1) 1) := by
  letI : IsFiniteMeasure circleInterval := ⟨by rw [circleInterval_mass]; exact ENNReal.one_lt_top⟩
  rw [unit_freq_pi_candidate d, unit_freq_pi_candidate (d+1)]
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
  have H := measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => circleInterval) (0 : Fin (d+1))
  have Hinv : MeasurePreserving E.symm (circleInterval.prod (Measure.pi (fun _ : Fin d => circleInterval))) (Measure.pi (fun _ : Fin (d+1) => circleInterval)) := by
    exact H.symm
  convert Hinv using 1
  funext z j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [E, MeasurableEquiv.piFinSuccAbove]

/-- Moment form of the finite exponent norm. -/
theorem norm_moment_candidate {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (G : X → E) (q : ℝ≥0∞) (hq : q ≠ 0) (ht : q ≠ ⊤) :
    (eLpNorm G q μ)^q.toReal = ∫⁻ x, (‖G x‖ₑ : ℝ≥0∞)^q.toReal ∂μ := by
  rw [eLpNorm_eq_eLpNorm' hq ht]
  exact (lintegral_rpow_enorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hq ht)).symm

/-- The mixed norm bound for the actual product measure, written in the
p-th power to avoid any auxiliary finiteness assumptions on constants. -/
theorem product_slice_power_candidate {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (F : X × Y → ℂ) (B : Y → ℝ) (hF : Measurable F) (hB : Measurable B)
    (hB0 : ∀ y, 0 ≤ B y) (p q : ℝ≥0∞) (hp : p ≠ 0) (hpt : p ≠ ⊤)
    (hq : q ≠ 0) (hqt : q ≠ ⊤) (C : ℝ≥0∞)
    (hs : ∀ y, eLpNorm (fun x => F (x,y)) q μ ≤ C * (ENNReal.ofReal (B y))^(1/p.toReal)) :
    (eLpNorm F q (μ.prod ν))^p.toReal ≤
      C^p.toReal * eLpNorm B (ENNReal.ofReal (q.toReal/p.toReal)) ν := by
  have P := ENNReal.toReal_pos hp hpt
  have Q := ENNReal.toReal_pos hq hqt
  let r : ℝ := q.toReal/p.toReal
  have R : 0 < r := div_pos Q P
  have e₁ : (1/p.toReal)*q.toReal = r := by dsimp [r]; ring
  have e₂ : q.toReal*(p.toReal/q.toReal) = p.toReal := by field_simp [Q.ne']
  have e₃ : r*(p.toReal/q.toReal) = 1 := by dsimp [r]; field_simp [P.ne',Q.ne']
  have E : (eLpNorm F q (μ.prod ν))^q.toReal ≤
      C^q.toReal * (eLpNorm B (ENNReal.ofReal r) ν)^r := by
    have HM : (eLpNorm B (ENNReal.ofReal r) ν)^r =
        ∫⁻ y, (‖B y‖ₑ : ℝ≥0∞)^r ∂ν := by
      simpa only [ENNReal.toReal_ofReal R.le] using
        (norm_moment_candidate ν B (ENNReal.ofReal r)
          (ne_of_gt (ENNReal.ofReal_pos.mpr R)) ENNReal.ofReal_ne_top)
    rw [norm_moment_candidate (μ.prod ν) F q hq hqt, HM]
    have hfM : Measurable (fun z : X × Y => (‖F z‖ₑ : ℝ≥0∞)^q.toReal) := by
      fun_prop
    have hbM : Measurable (fun y : Y => (‖B y‖ₑ : ℝ≥0∞)^r) := by
      fun_prop
    rw [lintegral_prod_symm _ hfM.aemeasurable]
    rw [← lintegral_const_mul _ hbM]
    apply lintegral_mono
    intro y
    change (∫⁻ x, (‖F (x,y)‖ₑ : ℝ≥0∞)^q.toReal ∂μ) ≤
      C^q.toReal * (‖B y‖ₑ : ℝ≥0∞)^r
    rw [← norm_moment_candidate μ (fun x => F (x,y)) q hq hqt]
    calc
      _ ≤ (C * (ENNReal.ofReal (B y))^(1/p.toReal))^q.toReal := ENNReal.rpow_le_rpow (hs y) Q.le
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ Q.le, ← ENNReal.rpow_mul, e₁,
          ← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg (hB0 y)]
  have H := ENNReal.rpow_le_rpow E (div_nonneg P.le Q.le)
  rw [← ENNReal.rpow_mul, e₂, ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg P.le Q.le),
    ← ENNReal.rpow_mul, e₂, ← ENNReal.rpow_mul, e₃, ENNReal.rpow_one] at H
  exact H

/-- Every actual finite-support input obeys its optimal transform constant. -/
theorem finite_transform_optimal_bound_candidate {d : ℕ} (T : Targets.Transform d)
    (p : ℝ≥0∞) (hp : p ≠ 0) (hz : T 1 0 = 0) (f : FinSeq d) :
    freqNorm 1 (Targets.conjExp p) (T 1 f) ≤ Targets.C T 1 p * seqNorm 1 p f := by
  by_cases hf : f = 0
  · subst f; simp [hz, freqNorm, seqNorm]
  have hn : (f : Seq d) ≠ 0 := by
    intro E; apply hf; ext n; exact congrFun E n
  apply (ENNReal.div_le_iff (seqNorm_ne_zero_of_ne_zero 1 (by norm_num) p hp _ hn)
    (finsupp_seqMem 1 (by norm_num) p hp f).2.ne).1
  exact le_iSup (fun v : {f : FinSeq d // f ≠ 0} =>
    freqNorm 1 (Targets.conjExp p) (T 1 v.val) / seqNorm 1 p v.val) ⟨f,hf⟩

/-- The moment of the actual lattice input is the sum of the moments of
its coordinate slices. -/
theorem slice_norm_power_candidate {d : ℕ} (f : FinSeq (d+1))
    (p : ℝ≥0∞) (hp : p ≠ 0) (ht : p ≠ ⊤) :
    (seqNorm 1 p f)^p.toReal = ∑ k ∈ headSupport f, (seqNorm 1 p (coordSlice f k))^p.toReal := by
  classical
  have P := ENNReal.toReal_pos hp ht
  have hpow (A : ℝ) (hA : 0 ≤ A) : (ENNReal.ofReal (A^(1/p.toReal)))^p.toReal = ENNReal.ofReal A := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hA _) P.le,
      ← Real.rpow_mul hA, one_div, inv_mul_cancel₀ P.ne', Real.rpow_one]
  rw [seqNorm_finite_real f.support _ p hp ht (fun n hn => by simpa [Finsupp.mem_support_iff] using hn),
    hpow _ (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _), coordSlice_moment_candidate f _ P,
    ofReal_sum_nonnegative _ _ (fun k => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [seqNorm_finite_real (tailSupport f) _ p hp ht (fun n hn => by
    rw [coordSlice_apply_candidate]; exact sliceValue_off_candidate f k n hn),
    hpow _ (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]

/-- The one-dimensional transforms coincide without a finite support restriction. -/
theorem sep_joint_dim_one_candidate (f : Seq 1) : sepHartley 1 f = jointHartley 1 f := by
  funext y
  simp [sepHartley, jointHartley, phase]

/-- The actual one-dimensional bound, mixed norm comparison, and induction
on dimension. No assumed tensorization upper bound is used. -/
theorem tensor_upper_induction_candidate (d : ℕ) (p : ℝ≥0∞) (hd : 0 < d)
    (hp : 1 < p) (hp2 : p < 2) (f : FinSeq d) :
    freqNorm 1 (Targets.conjExp p) (sepHartley 1 f) ≤
      (Targets.C (@jointHartley 1) 1 p)^d * seqNorm 1 p f := by
  classical
  let q := Targets.conjExp p
  let C := Targets.C (@jointHartley 1) 1 p
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans hp)
  have hpt : p ≠ ⊤ := ne_of_lt (hp2.trans (by norm_num))
  have hpi : p⁻¹ < 1 := by simpa using ENNReal.inv_lt_inv.mpr hp
  have hq0 : q ≠ 0 := by
    unfold q Targets.conjExp
    exact ENNReal.inv_ne_zero.mpr (ne_of_lt (tsub_le_self.trans_lt ENNReal.one_lt_top))
  have hqt : q ≠ ⊤ := by
    unfold q Targets.conjExp
    exact ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hpi))
  have P := ENNReal.toReal_pos hp0 hpt
  have Q := ENNReal.toReal_pos hq0 hqt
  have hqge : p ≤ q := by
    have H : (2 : ℝ≥0∞)⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.mpr hp2.le
    have J : 1 - p⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := by
      calc
        _ ≤ 1 - (2 : ℝ≥0∞)⁻¹ := tsub_le_tsub_left H _
        _ = _ := by norm_num
    exact hp2.le.trans (by simpa [q, Targets.conjExp] using ENNReal.inv_le_inv.mpr J)
  have hR : 1 ≤ q.toReal/p.toReal := (le_div_iff₀ P).2 (by simpa using ENNReal.toReal_mono hqt hqge)
  have hr : 1 ≤ ENNReal.ofReal (q.toReal/p.toReal) := by simpa using ENNReal.ofReal_le_ofReal hR
  have he : ENNReal.ofReal (q.toReal/p.toReal) * ENNReal.ofReal p.toReal = q := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ P.ne', ENNReal.ofReal_toReal hqt]
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd0 : d = 0
    · subst d
      rw [sep_joint_dim_one_candidate, pow_one]
      exact finite_transform_optimal_bound_candidate jointHartley p hp0 (by funext y; simp [jointHartley]) f
    have hd' : 0 < d := Nat.pos_of_ne_zero hd0
    let G : ℤ → Frequency d → ℂ := fun k => sepHartley 1 (coordSlice f k)
    let B : Frequency d → ℝ := fun y => ∑ k ∈ headSupport f, ‖G k y‖^p.toReal
    have hG (k : ℤ) : Continuous (G k) := sep_continuous 1 (by norm_num) _ (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero _)
    have hB : Continuous B := by
      unfold B
      apply continuous_finset_sum
      intro k hk
      exact (Real.continuous_rpow_const P.le).comp (hG k).norm
    have hB0 (y : Frequency d) : 0 ≤ B y := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
    let F : ℝ × Frequency d → ℂ := fun z => sepHartley 1 f (Fin.cons z.1 z.2)
    have hcons : Continuous (fun z : ℝ × Frequency d =>
        Fin.cons (α := fun _ : Fin (d+1) => ℝ) z.1 z.2) := by
      apply continuous_pi
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa only [Fin.cons_zero] using
          (continuous_fst : Continuous (fun z : ℝ × Frequency d => z.1))
      · simpa only [Fin.cons_succ] using
          ((continuous_apply i).comp
            (continuous_snd : Continuous (fun z : ℝ × Frequency d => z.2)))
    have hF : Continuous F :=
      (sep_continuous 1 (by norm_num) f (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero f)).comp hcons
    letI : IsFiniteMeasure circleInterval := ⟨by rw [circleInterval_mass]; exact ENNReal.one_lt_top⟩
    letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
    have hs (y : Frequency d) : eLpNorm (fun t => F (t,y)) q circleInterval ≤ C * (ENNReal.ofReal (B y))^(1/p.toReal) := by
      let u := sliceFrequencyInput f y
      have E : (fun t => F (t,y)) = fun t => jointHartley 1 u (fun _ => t) := by
        funext t; exact (sliceFrequencyInput_transform_candidate f t y).symm
      rw [E]
      have H := finite_transform_optimal_bound_candidate jointHartley p hp0 (by funext y; simp [jointHartley]) u
      have hm : MeasurePreserving (fun t : ℝ => (fun _ : Fin 1 => t)) circleInterval (freqMeasure 1 1) := by
        have hc : Measurable (fun t : ℝ => (fun _ : Fin 1 => t)) :=
          measurable_pi_lambda _ (fun _ => measurable_id)
        have heval : Measurable (fun y : Frequency 1 => y 0) := measurable_pi_apply _
        refine ⟨hc, ?_⟩
        have H := freqMeasure_eval (d := 0) (0 : Fin 1)
        have E : ((fun t : ℝ => (fun _ : Fin 1 => t)) ∘
            (fun y : Frequency 1 => y 0)) = id := by
          funext y j
          change y 0 = y j
          rw [show j = 0 from Subsingleton.elim _ _]
        calc
          Measure.map (fun t : ℝ => (fun _ : Fin 1 => t)) circleInterval =
              Measure.map (fun t : ℝ => (fun _ : Fin 1 => t))
                (Measure.map (fun y : Frequency 1 => y 0) (freqMeasure 1 1)) :=
            congrArg (Measure.map (fun t : ℝ => (fun _ : Fin 1 => t))) H.symm
          _ = Measure.map ((fun t : ℝ => (fun _ : Fin 1 => t)) ∘
                (fun y : Frequency 1 => y 0)) (freqMeasure 1 1) :=
            Measure.map_map hc heval
          _ = freqMeasure 1 1 := by rw [E, Measure.map_id]
      have hn : eLpNorm (fun t => jointHartley 1 u (fun _ => t)) q circleInterval =
          freqNorm 1 q (jointHartley 1 u) :=
        eLpNorm_comp_measurePreserving (p := q)
          (joint_continuous 1 (by norm_num) u
            (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero u)).aestronglyMeasurable hm
      rw [hn]
      rw [sliceFrequencyInput_norm_candidate f y p hp0 hpt,
        ← ENNReal.ofReal_rpow_of_nonneg (hB0 y) (by positivity)] at H
      exact H
    have H := product_slice_power_candidate circleInterval (freqMeasure d 1) F B hF.measurable hB.measurable hB0 p q hp0 hpt hq0 hqt C hs
    have HF : eLpNorm F q (circleInterval.prod (freqMeasure d 1)) = freqNorm 1 q (sepHartley 1 f) := by
      have hm := freq_cons_preserving_candidate d
      have hn := eLpNorm_map_measure (p := q) (μ := circleInterval.prod (freqMeasure d 1))
        (sep_continuous 1 (by norm_num) _ (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero f)).aestronglyMeasurable hm.measurable.aemeasurable
      rw [hm.map_eq] at hn
      exact hn.symm
    rw [HF] at H
    have HM := mixed_norm_power_candidate (freqMeasure d 1) (ENNReal.ofReal (q.toReal/p.toReal)) q p.toReal P hr he
      (headSupport f) G (fun k => (hG k).aestronglyMeasurable)
    have Hs : (∑ k ∈ headSupport f, (eLpNorm (G k) q (freqMeasure d 1))^p.toReal) ≤
        (C^d)^p.toReal * (seqNorm 1 p f)^p.toReal := by
      rw [slice_norm_power_candidate f p hp0 hpt, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      rw [← ENNReal.mul_rpow_of_nonneg _ _ P.le]
      exact ENNReal.rpow_le_rpow (ih hd' (coordSlice f k)) P.le
    have Hfinal : (freqNorm 1 q (sepHartley 1 f))^p.toReal ≤ (C^(d+1) * seqNorm 1 p f)^p.toReal := by
      calc
        _ ≤ C^p.toReal * eLpNorm B (ENNReal.ofReal (q.toReal/p.toReal)) (freqMeasure d 1) := H
        _ ≤ C^p.toReal * ((C^d)^p.toReal * (seqNorm 1 p f)^p.toReal) := mul_le_mul_left' (HM.trans Hs) _
        _ = _ := by rw [pow_succ, ENNReal.mul_rpow_of_nonneg _ _ P.le, ENNReal.mul_rpow_of_nonneg _ _ P.le]; ac_rfl
    exact (ENNReal.rpow_le_rpow_iff P).mp Hfinal

/-- The complete equality target, including both endpoints and physical h. -/
theorem exact_tensorization_candidate : Targets.ExactTensorization :=
  tensorization_from_slice_bound_candidate tensor_upper_induction_candidate

example : Targets.ExactTensorization := exact_tensorization_candidate

end Hartley
