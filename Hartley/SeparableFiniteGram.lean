import Hartley.FinitePlancherel
import Hartley.HYEndpoints

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-- Actual separable kernel, and its finite-support expansion. -/
noncomputable def sepKernelOne {d : ℕ} (n : Lattice d) (y : Frequency d) : ℂ :=
  ∏ j, (cas ((n j : ℝ)*y j) : ℂ)

theorem sep_finsupp_sum_one {d : ℕ} (f : FinSeq d) (y : Frequency d) :
    sepHartley 1 f y = ∑ n ∈ f.support, f n * sepKernelOne n y := by
  classical
  unfold sepHartley sepKernelOne
  simp only [Complex.ofReal_one,one_pow,one_mul]
  apply tsum_eq_sum
  intro n hn
  rw [show f n = 0 by simpa [Finsupp.mem_support_iff] using hn,zero_mul]

theorem circle_hartley_pair (m n : ℤ) :
    (∫ t, (cas ((m : ℝ)*t) : ℂ)*(cas ((n : ℝ)*t) : ℂ) ∂circleInterval) = if m = n then 1 else 0 := by
  let G : ℝ → ℂ := fun t => (cas ((m : ℝ)*t) : ℂ)*(cas ((n : ℝ)*t) : ℂ)
  have hc : Continuous G := by unfold G cas; fun_prop
  have H := integral_map (μ := freqMeasure 1 1) (measurable_pi_apply (0 : Fin 1)).aemeasurable hc.aestronglyMeasurable
  rw [freqMeasure_eval (0 : Fin 1)] at H
  have E := hartley_character_pair_one (fun _ : Fin 1 => m) (fun _ : Fin 1 => n)
  have he : (fun _ : Fin 1 => m) = (fun _ : Fin 1 => n) ↔ m = n := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; subst n; rfl
  simp only [phase,one_mul,Fin.sum_univ_one,he] at E
  exact H.trans E

theorem raw_circle_hartley_pair (m n : ℤ) :
    (∫ t, (cas ((m : ℝ)*t) : ℂ)*(cas ((n : ℝ)*t) : ℂ) ∂rawCircle) =
      if m = n then ((2*Real.pi : ℝ) : ℂ) else 0 := by
  have H := circle_hartley_pair m n
  change (∫ t, (cas ((m : ℝ)*t) : ℂ)*(cas ((n : ℝ)*t) : ℂ)
    ∂(ENNReal.ofReal ((2*Real.pi)⁻¹) • rawCircle)) = _ at H
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Complex.real_smul] at H
  push_cast at H
  have hp : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : 2*Real.pi ≠ 0)
  by_cases h : m = n <;> simp only [h,if_true,if_false] at H ⊢ <;>
    (apply (mul_left_cancel₀ (inv_ne_zero hp)); rw [H]; field_simp [hp])
  all_goals norm_num [Complex.ofReal_mul]

/-- Tensor product Gram matrix on the actual continuous frequency box. -/
theorem sep_kernel_pair_one {d : ℕ} (m n : Lattice d) :
    (∫ y, sepKernelOne m y * sepKernelOne n y ∂freqMeasure d 1) = if m = n then 1 else 0 := by
  classical
  have Hbox : box d 1 = Set.univ.pi (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi) := by
    ext y; simp [box, Set.mem_Icc, Pi.le_def]
  have Hr : (volume : Measure (Frequency d)).restrict (box d 1) = Measure.pi (fun _ : Fin d => rawCircle) := by
    rw [Hbox]
    exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) _
  simp only [freqMeasure,Hr,integral_smul_measure,sepKernelOne,← Finset.prod_mul_distrib]
  -- Instantiate the dependent product family before rewriting the integral.
  letI : SigmaFinite rawCircle := by
    unfold rawCircle
    infer_instance
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (ι := Fin d) (E := fun _ => ℝ) (μ := fun _ => rawCircle)
    (fun j t => (cas ((m j : ℝ) * t) : ℂ) * (cas ((n j : ℝ) * t) : ℂ))]
  simp_rw [raw_circle_hartley_pair]
  by_cases h : m = n
  · subst n
    simp only [if_true,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
    push_cast
    field_simp [Real.pi_ne_zero]
  · obtain ⟨j,hj⟩ : ∃ j : Fin d, m j ≠ n j := by
      by_contra! H; exact h (funext H)
    have H : (∏ i : Fin d, if m i = n i then ((2*Real.pi : ℝ) : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
    rw [H,smul_zero,if_neg h]

theorem sep_kernel_pair_integrable {d : ℕ} (m n : Lattice d) :
    Integrable (fun y => sepKernelOne m y * sepKernelOne n y) (freqMeasure d 1) := by
  letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  apply Integrable.of_bound (by apply Continuous.aestronglyMeasurable; unfold sepKernelOne cas; fun_prop) ((Real.sqrt 2)^d * (Real.sqrt 2)^d)
  apply Filter.Eventually.of_forall
  intro y
  rw [norm_mul]
  exact mul_le_mul (by simpa [sepKernelOne] using sep_kernel_norm_bound 1 m y)
    (by simpa [sepKernelOne] using sep_kernel_norm_bound 1 n y) (norm_nonneg _) (by positivity)

theorem sep_kernel_real {d : ℕ} (n : Lattice d) (y : Frequency d) :
    (starRingEnd ℂ) (sepKernelOne n y) = sepKernelOne n y := by
  simp [sepKernelOne, map_prod, Complex.conj_ofReal]

theorem inverseSep_finsupp_one {d : ℕ} (f : FinSeq d) :
    inverseSep 1 (sepHartley 1 f) = (f : Seq d) := by
  funext n
  unfold inverseSep
  simp only [one_mul]
  simp_rw [sep_finsupp_sum_one]
  exact finite_gram_synthesis sepKernelOne sepKernelOne sep_kernel_pair_integrable sep_kernel_pair_one f n

theorem sep_parseval_finsupp_one {d : ℕ} (f g : FinSeq d) :
    (∫ y, sepHartley 1 f y * (starRingEnd ℂ) (sepHartley 1 g y) ∂freqMeasure d 1) =
      ∑ n ∈ g.support, f n * (starRingEnd ℂ) (g n) := by
  classical
  simp_rw [sep_finsupp_sum_one,map_sum,map_mul,sep_kernel_real]
  exact finite_gram_pair sepKernelOne sepKernelOne sep_kernel_pair_integrable sep_kernel_pair_one f g

/-- All three finite-support L² identities in the manuscript's actual
normalization at h=1. No claim about surjectivity of the L² completion. -/
theorem finite_parseval_norm {d : ℕ} (T : Seq d → Frequency d → ℂ)
    (f : FinSeq d) (hc : Continuous (T f)) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ y, ‖T f y‖ ≤ M)
    (hP : (∫ y, T f y * (starRingEnd ℂ) (T f y) ∂freqMeasure d 1) =
       ∑ n ∈ f.support, f n * (starRingEnd ℂ) (f n)) :
    freqNorm 1 2 (T f) = seqNorm 1 2 f := by
  letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  have H : (∫ y, ‖T f y‖ ^ (2 : ℝ) ∂freqMeasure d 1) = ∑ n ∈ f.support, ‖f n‖ ^ (2 : ℝ) := by
    simp_rw [Complex.mul_conj, ← Complex.sq_norm] at hP
    simp_rw [integral_complex_ofReal, ← Complex.ofReal_sum] at hP
    have E := congrArg Complex.re hP
    simpa [Real.rpow_natCast, pow_two, Complex.mul_re] using E
  rw [freqNorm,bounded_eLpNorm_formula _ hc M hM hb 2 (by norm_num) (by norm_num),
    seqNorm_finite_real f.support _ 2 (by norm_num) (by norm_num) (fun n hn => by simpa [Finsupp.mem_support_iff] using hn)]
  have hp : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [hp,H]
  have hS : 0 ≤ ∑ n ∈ f.support, ‖f n‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg (fun n _ => Real.rpow_nonneg (norm_nonneg (f n)) _)
  exact (ENNReal.ofReal_rpow_of_nonneg hS (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm

/-- Exact norm on the finite-support subspace, as required before completion. -/
theorem joint_finite_l2_candidate {d : ℕ} (f : FinSeq d) :
    freqNorm 1 2 (jointHartley 1 f) = seqNorm 1 2 f := by
  obtain ⟨hc,M,hM⟩ := charPoly_continuous_bounded (charPoly_joint f)
  exact finite_parseval_norm (jointHartley 1) f hc M ((norm_nonneg _).trans (hM 0)) hM (joint_parseval_finsupp_one f f)

theorem sep_finite_l2_candidate {d : ℕ} (f : FinSeq d) :
    freqNorm 1 2 (sepHartley 1 f) = seqNorm 1 2 f := by
  have hm := finsupp_seqMem 1 (by norm_num) 1 one_ne_zero f
  have hs := seqMem_one_summable 1 (by norm_num) _ hm
  let M := (∑' n, ‖f n‖) * (Real.sqrt 2)^d
  exact finite_parseval_norm (sepHartley 1) f (sep_continuous 1 (by norm_num) _ hm) M
    ((norm_nonneg _).trans (sep_l1_real_bound f hs 0)) (sep_l1_real_bound f hs) (sep_parseval_finsupp_one f f)

theorem fourier_finite_l2_candidate {d : ℕ} (f : FinSeq d) :
    freqNorm 1 2 (fourier 1 f) = seqNorm 1 2 f := by
  have hm := finsupp_seqMem 1 (by norm_num) 1 one_ne_zero f
  have hs := seqMem_one_summable 1 (by norm_num) _ hm
  let M := ∑' n, ‖f n‖
  have hb (y : Frequency d) : ‖fourier 1 f y‖ ≤ M := by
    simpa [M] using fourier_l1_bound 1 (by norm_num) f hs y
  exact finite_parseval_norm (fourier 1) f (fourier_continuous 1 (by norm_num) _ hs) M
    ((norm_nonneg _).trans (hb 0)) hb (fourier_parseval_finsupp_one f f)

theorem C_two_from_finite_isometry {d : ℕ} (T : Targets.Transform d)
    (hT : ∀ f : FinSeq d, freqNorm 1 2 (T 1 f) = seqNorm 1 2 f) : Targets.C T 1 2 = 1 := by
  classical
  unfold Targets.C
  have H (f : {f : FinSeq d // f ≠ 0}) : freqNorm 1 (Targets.conjExp 2) (T 1 f.val) / seqNorm 1 2 f.val = 1 := by
    rw [show Targets.conjExp 2 = 2 by norm_num [Targets.conjExp], hT]
    have hf : (f.val : Seq d) ≠ 0 := by
      intro E; apply f.property; ext n; exact congrFun E n
    exact ENNReal.div_self (seqNorm_ne_zero_of_ne_zero 1 (by norm_num) 2 (by norm_num) _ hf)
      (finsupp_seqMem 1 (by norm_num) 2 (by norm_num) f.val).2.ne
  let f : FinSeq d := Finsupp.single 0 1
  have hf : f ≠ 0 := by intro E; have J := congrArg (fun u : FinSeq d => u 0) E; simp [f] at J
  apply le_antisymm (iSup_le fun f => (H f).le)
  let v : {v : FinSeq d // v ≠ 0} := ⟨f, hf⟩
  calc
    1 = freqNorm 1 (Targets.conjExp 2) (T 1 v.val) / seqNorm 1 2 v.val := (H v).symm
    _ ≤ _ := le_iSup (fun u : {u : FinSeq d // u ≠ 0} =>
      freqNorm 1 (Targets.conjExp 2) (T 1 u.val) / seqNorm 1 2 u.val) v

theorem C_two_all_candidate (d : ℕ) (h : ℝ) (hd : 0 < d) (hh : 0 < h) :
    Targets.C (@fourier d) h 2 = 1 ∧ Targets.C (@jointHartley d) h 2 = 1 ∧ Targets.C (@sepHartley d) h 2 = 1 := by
  obtain ⟨hf,hj,hs⟩ := scaling_candidate d h 2 hd hh (by norm_num) (by norm_num)
  rw [hf,hj,hs]
  exact ⟨C_two_from_finite_isometry _ fourier_finite_l2_candidate,
    C_two_from_finite_isometry _ joint_finite_l2_candidate,
    C_two_from_finite_isometry _ sep_finite_l2_candidate⟩

end Hartley
