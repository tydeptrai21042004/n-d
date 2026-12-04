import Hartley.SeparableFiniteGram
import Hartley.FourthMomentWitness

open MeasureTheory Filter
open scoped BigOperators ENNReal
namespace Hartley

/-! Tensor products on the actual finite-support lattice domain. All norm
identities below use the manuscript's measures, not sampled frequency grids. -/

def tensorIndex {d : ℕ} {f : FinSeq 1}
    (a : Fin d → {n : Lattice 1 // n ∈ f.support}) : Lattice d :=
  fun j => (a j).val 0

theorem tensorIndex_injective {d : ℕ} (f : FinSeq 1) :
    Function.Injective (@tensorIndex d f) := by
  intro a b H
  funext j
  apply Subtype.ext
  funext k
  have hk : k = 0 := Subsingleton.elim _ _
  simpa [hk, tensorIndex] using congrFun H j

noncomputable def tensorSupport (d : ℕ) (f : FinSeq 1) : Finset (Lattice d) := by
  classical
  exact Finset.univ.image (@tensorIndex d f)

noncomputable def tensorValue {d : ℕ} (f : FinSeq 1) (n : Lattice d) : ℂ :=
  ∏ j, f (fun _ => n j)

theorem tensorValue_off_support {d : ℕ} (f : FinSeq 1) (n : Lattice d)
    (hn : n ∉ tensorSupport d f) : tensorValue f n = 0 := by
  classical
  by_contra h
  have hs (j : Fin d) : (fun _ : Fin 1 => n j) ∈ f.support := by
    apply Finsupp.mem_support_iff.mpr
    intro hz
    apply h
    exact Finset.prod_eq_zero (Finset.mem_univ j) hz
  let a : Fin d → {k : Lattice 1 // k ∈ f.support} := fun j => ⟨_, hs j⟩
  exact hn (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)

noncomputable def tensorWitness (d : ℕ) (f : FinSeq 1) : FinSeq d :=
  (⟨tensorSupport d f, tensorValue f, tensorValue_off_support f⟩ : SupportedInput (Lattice d)).toFinsupp

theorem tensorWitness_apply {d : ℕ} (f : FinSeq 1) (n : Lattice d) :
    tensorWitness d f n = ∏ j, f (fun _ => n j) :=
  supported_toFinsupp_apply _ _

theorem tensorWitness_nonzero (d : ℕ) (f : FinSeq 1) (hf : f ≠ 0) : tensorWitness d f ≠ 0 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, f n ≠ 0 := by
    by_contra! H
    exact hf (by ext n; simp [H n])
  intro E
  have H := congrArg (fun a : FinSeq d => a (fun _ => n 0)) E
  change tensorWitness d f (fun _ => n 0) = 0 at H
  rw [tensorWitness_apply] at H
  have he : (fun _ : Fin 1 => n 0) = n := by
    funext j; have hj : j = 0 := Subsingleton.elim _ _; simp [hj]
  simp [he, pow_ne_zero _ hn] at H

theorem tensor_support_sum {d : ℕ} (f : FinSeq 1) (G : Lattice d → ℂ) :
    (∑ n ∈ tensorSupport d f, G n) = ∑ a : Fin d → {n : Lattice 1 // n ∈ f.support}, G (tensorIndex a) := by
  classical
  unfold tensorSupport
  rw [Finset.sum_image (fun a _ b _ H => tensorIndex_injective f H)]

theorem tensorWitness_transform {d : ℕ} (f : FinSeq 1) (y : Frequency d) :
    sepHartley 1 (tensorWitness d f) y = ∏ j, jointHartley 1 f (fun _ => y j) := by
  classical
  unfold sepHartley
  simp only [Complex.ofReal_one, one_pow, one_mul]
  rw [tsum_eq_sum (s := tensorSupport d f)]
  · rw [tensor_support_sum]
    simp only [tensorWitness_apply, tensorIndex]
    have hconst (n : Lattice 1) : (fun _ : Fin 1 => n 0) = n := by
      funext k; have hk : k = 0 := Subsingleton.elim _ _; simp [hk]
    simp_rw [hconst, ← Finset.prod_mul_distrib]
    calc
      _ = ∏ j : Fin d, ∑ k : {n : Lattice 1 // n ∈ f.support},
          f k.val * (cas ((k.val 0 : ℝ) * y j) : ℂ) :=
        (Fintype.prod_sum (fun (j : Fin d) (k : {n : Lattice 1 // n ∈ f.support}) =>
          f k.val * (cas ((k.val 0 : ℝ) * y j) : ℂ))).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [joint_finsupp_partial]
        simp only [jointPartial, Complex.ofReal_one, one_pow, one_mul, phase, Fin.sum_univ_one]
        simpa using (Finset.sum_attach f.support (fun n => f n * (cas ((n 0 : ℝ) * y j) : ℂ)))
  · intro n hn
    rw [show tensorWitness d f n = tensorValue f n from tensorWitness_apply f n,
      tensorValue_off_support f n hn, zero_mul]

/-- Finite products commute with a nonnegative real power. -/
theorem tensor_real_prod_rpow {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (p : ℝ) :
    (∏ i ∈ s, a i) ^ p = ∏ i ∈ s, (a i)^p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (ha i) (Finset.prod_nonneg (fun j _ => ha j)), ih]

/-- Exact counting norm of the tensor for all positive finite exponents. -/
theorem tensorWitness_seqNorm {d : ℕ} (f : FinSeq 1) (p : ℝ≥0∞)
    (hp : p ≠ 0) (ht : p ≠ ⊤) :
    seqNorm 1 p (tensorWitness d f) = (seqNorm 1 p f)^d := by
  classical
  rw [seqNorm_finite_real (tensorSupport d f) _ p hp ht (fun n hn => by
      exact tensorValue_off_support f n hn),
    seqNorm_finite_real f.support _ p hp ht (fun n hn => by
      simpa [Finsupp.mem_support_iff] using hn)]
  have hconst (n : Lattice 1) : (fun _ : Fin 1 => n 0) = n := by
    funext k; have hk : k = 0 := Subsingleton.elim _ _; simp [hk]
  let A : ℝ := ∑ n ∈ f.support, ‖f n‖ ^ p.toReal
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  have H : (∑ n ∈ tensorSupport d f, ‖tensorWitness d f n‖ ^ p.toReal) = A^d := by
    unfold tensorSupport
    rw [Finset.sum_image (fun a _ b _ E => tensorIndex_injective f E)]
    simp only [tensorWitness_apply, tensorIndex, hconst, norm_prod]
    simp_rw [tensor_real_prod_rpow _ _ (fun _ => norm_nonneg _) p.toReal]
    have E : (∑ n : {n : Lattice 1 // n ∈ f.support}, ‖f n.val‖ ^ p.toReal) = A := by
      simpa [A] using (Finset.sum_attach f.support (fun n => ‖f n‖ ^ p.toReal))
    calc
      _ = (∑ n : {n : Lattice 1 // n ∈ f.support}, ‖f n.val‖ ^ p.toReal)^d :=
        (Fintype.sum_pow (fun n : {n : Lattice 1 // n ∈ f.support} => ‖f n.val‖ ^ p.toReal) d).symm
      _ = A^d := congrArg (fun r : ℝ => r^d) E
  rw [H, ← ENNReal.ofReal_pow (Real.rpow_nonneg hA _)]
  congr 1
  calc
    (A^d) ^ (1/p.toReal) = A ^ ((d : ℝ)*(1/p.toReal)) := by
      rw [Real.rpow_mul hA, Real.rpow_natCast]
    _ = A ^ ((1/p.toReal)*(d : ℝ)) := by rw [mul_comm]
    _ = (A ^ (1/p.toReal))^d := by rw [Real.rpow_mul hA, Real.rpow_natCast]

/-- Product integration on the actual normalized frequency box. -/
theorem freq_integral_product {d : ℕ} (g : ℝ → ℝ) (_hg : Continuous g) :
    (∫ y : Frequency d, ∏ j, g (y j) ∂freqMeasure d 1) =
      (∫ t, g t ∂circleInterval)^d := by
  classical
  have Hbox : box d 1 = Set.univ.pi (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi) := by
    ext y; simp [box, Set.mem_Icc, Pi.le_def]
  have Hr : (volume : Measure (Frequency d)).restrict (box d 1) =
      Measure.pi (fun _ : Fin d => rawCircle) := by
    rw [Hbox]
    exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) _
  simp only [freqMeasure, Hr, circleInterval, integral_smul_measure]
  -- Instantiate the dependent product family before rewriting the integral.
  letI : SigmaFinite rawCircle := by
    unfold rawCircle
    infer_instance
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (ι := Fin d) (E := fun _ => ℝ) (μ := fun _ => rawCircle)
    (fun _ t => g t)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change ENNReal.toReal (ENNReal.ofReal (((2 * Real.pi)^d)⁻¹)) * _ = _
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  simp [rawCircle, mul_pow, inv_pow, smul_eq_mul]

/-- General finite frequency moment of a tensor witness. -/
theorem tensorWitness_freqNorm {d : ℕ} (f : FinSeq 1) (q : ℝ≥0∞)
    (hq : q ≠ 0) (ht : q ≠ ⊤) :
    freqNorm 1 q (sepHartley 1 (tensorWitness d f)) =
      (freqNorm 1 q (jointHartley 1 f))^d := by
  let G : Frequency 1 → ℂ := jointHartley 1 f
  let S : Frequency d → ℂ := sepHartley 1 (tensorWitness d f)
  let g : ℝ → ℝ := fun t => ‖G (fun _ => t)‖ ^ q.toReal
  letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  letI : IsFiniteMeasure (freqMeasure 1 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  obtain ⟨hc,M,hM⟩ := charPoly_continuous_bounded (charPoly_joint f)
  have hM0 : 0 ≤ M := (norm_nonneg (G 0)).trans (hM 0)
  have hS : S = fun y => ∏ j, G (fun _ => y j) := funext (tensorWitness_transform f)
  have hSc : Continuous S := by rw [hS]; fun_prop
  have hSb (y : Frequency d) : ‖S y‖ ≤ M^d := by
    rw [hS, norm_prod]
    exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hM (fun _ => y j))).trans_eq (by simp)
  have hg : Continuous g := by
    unfold g
    exact (Real.continuous_rpow_const ENNReal.toReal_nonneg).comp (hc.norm.comp (by fun_prop))
  have H : (∫ y, ‖S y‖ ^ q.toReal ∂freqMeasure d 1) =
      (∫ y, ‖G y‖ ^ q.toReal ∂freqMeasure 1 1)^d := by
    have E : (fun y => ‖S y‖ ^ q.toReal) = fun y : Frequency d => ∏ j, g (y j) := by
      funext y
      rw [hS, norm_prod, tensor_real_prod_rpow _ _ (fun _ => norm_nonneg _)]
    rw [E, freq_integral_product g hg]
    have E1 : (fun y : Frequency 1 => ‖G y‖ ^ q.toReal) = fun y => g (y 0) := by
      funext y
      have he : (fun _ : Fin 1 => y 0) = y := by
        funext j; have hj : j = 0 := Subsingleton.elim _ _; simp [hj]
      simp [g, he]
    rw [E1, ← integral_map (measurable_pi_apply (0 : Fin 1)).aemeasurable hg.aestronglyMeasurable,
      freqMeasure_eval (0 : Fin 1)]
  unfold freqNorm
  rw [bounded_eLpNorm_formula S hSc (M^d) (pow_nonneg hM0 _) hSb q hq ht,
    bounded_eLpNorm_formula G hc M hM0 hM q hq ht, H,
    ENNReal.ofReal_pow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  let A := ENNReal.ofReal (∫ y, ‖G y‖ ^ q.toReal ∂freqMeasure 1 1)
  change (A^d) ^ (1/q.toReal) = (A ^ (1/q.toReal))^d
  calc
    _ = A ^ ((d : ℝ)*(1/q.toReal)) := by rw [ENNReal.rpow_mul, ENNReal.rpow_natCast]
    _ = A ^ ((1/q.toReal)*(d : ℝ)) := by rw [mul_comm]
    _ = _ := by rw [ENNReal.rpow_mul, ENNReal.rpow_natCast]

/-- Every nonzero one-dimensional witness transfers its full norm ratio. -/
theorem tensor_ratio_transfer (d : ℕ) (f : FinSeq 1) (hf : f ≠ 0)
    (p : ℝ≥0∞) (hp : p ≠ 0) (ht : p ≠ ⊤)
    (hq : Targets.conjExp p ≠ 0) (hqt : Targets.conjExp p ≠ ⊤) :
    (freqNorm 1 (Targets.conjExp p) (jointHartley 1 f) / seqNorm 1 p f)^d ≤
      Targets.C (@sepHartley d) 1 p := by
  have Hdiv (x y : ℝ≥0∞) : (x / y)^d = x^d / y^d := by
    simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
  rw [Hdiv, ← tensorWitness_seqNorm f p hp ht, ← tensorWitness_freqNorm f _ hq hqt]
  exact le_iSup (fun v : {f : FinSeq d // f ≠ 0} =>
    freqNorm 1 (Targets.conjExp p) (sepHartley 1 v.val) / seqNorm 1 p v.val)
    ⟨tensorWitness d f, tensorWitness_nonzero d f hf⟩

/-- Taking suprema after the tensor witness construction, including the
    possibility of an extended-real optimal constant. -/
theorem tensor_constant_lower_unit (d : ℕ) (hd : 0 < d) (p : ℝ≥0∞)
    (hp : 1 < p) (hp2 : p ≤ 2) :
    (Targets.C (@jointHartley 1) 1 p)^d ≤ Targets.C (@sepHartley d) 1 p := by
  have hi : p⁻¹ < 1 := by simpa using ENNReal.inv_lt_inv.mpr hp
  have hz : (1 : ℝ≥0∞) - p⁻¹ ≠ 0 := ne_of_gt (tsub_pos_of_lt hi)
  have ht : (1 : ℝ≥0∞) - p⁻¹ ≠ ⊤ := ne_of_lt (tsub_le_self.trans_lt ENNReal.one_lt_top)
  let B := Targets.C (@sepHartley d) 1 p
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have H : Targets.C (@jointHartley 1) 1 p ≤ B ^ (1/(d : ℝ)) := by
    change (⨆ f : {f : FinSeq 1 // f ≠ 0}, freqNorm 1 (Targets.conjExp p) (jointHartley 1 f.val) / seqNorm 1 p f.val) ≤ B ^ (1/(d : ℝ))
    apply iSup_le
    intro f
    rw [one_div]
    apply (ENNReal.le_rpow_inv_iff hdR).2
    rw [ENNReal.rpow_natCast]
    apply tensor_ratio_transfer d f.val f.property p (ne_of_gt (zero_lt_one.trans hp))
      (ne_of_lt (hp2.trans_lt (by norm_num)))
    · simp [Targets.conjExp, ht]
    · simp [Targets.conjExp, hz]
  have E := pow_le_pow_left' H d
  have hdE : (1/(d : ℝ)) * d = 1 := by field_simp [hdR.ne']
  have HB : (B ^ (1/(d : ℝ)))^d = B := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hdE, ENNReal.rpow_one]
  rwa [HB] at E

/-- Full lower half of the tensorization identity, for the physical h and
    all manuscript exponents, including the endpoint p=1. -/
theorem tensor_constant_lower_candidate (d : ℕ) (h : ℝ) (p : ℝ≥0∞)
    (hd : 0 < d) (hh : 0 < h) (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    (Targets.C (@jointHartley 1) 1 p)^d ≤ Targets.C (@sepHartley d) h p := by
  rcases eq_or_lt_of_le hp with he | hi
  · subst p
    exact (tensorization_one_candidate d h hd hh).ge
  · rw [(scaling_candidate d h p hd hh hp hp2).2.2]
    exact tensor_constant_lower_unit d hd p hi hp2

/-- Completes the separable clause of prop:HY-lower-four-thirds using the
    actual tensor witness lower bound, not the unproved tensorization upper bound. -/
theorem improved_four_thirds_sep_candidate (d : ℕ) (h : ℝ) (hd : 0 < d) (hh : 0 < h) :
    (15107/9826 : ℝ≥0∞)^d ≤ (Targets.C (@sepHartley d) h (4/3))^4 := by
  have H := pow_le_pow_left' improved_four_thirds_candidate d
  have he : (4/3 : ℝ≥0∞) = ENNReal.ofReal (4/3 : ℝ) := by
    simpa only [ENNReal.ofReal_ofNat] using
      (ENNReal.ofReal_div_of_pos (x := (4 : ℝ)) (by norm_num : (0 : ℝ) < 3)).symm
  have hp : (1 : ℝ≥0∞) ≤ 4/3 := by
    calc
      1 = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (4/3 : ℝ) := ENNReal.ofReal_le_ofReal (by norm_num)
      _ = 4/3 := he.symm
  have hp2 : (4/3 : ℝ≥0∞) ≤ 2 := by
    calc
      4/3 = ENNReal.ofReal (4/3 : ℝ) := he
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by norm_num)
      _ = 2 := ENNReal.ofReal_ofNat 2
  have T := pow_le_pow_left' (tensor_constant_lower_candidate d h (4/3) hd hh hp hp2) 4
  rw [← pow_mul] at H T
  rw [Nat.mul_comm 4 d] at H
  exact H.trans T

end Hartley
