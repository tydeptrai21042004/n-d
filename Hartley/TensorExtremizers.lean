import Hartley.TensorInduction
import Hartley.InfinityCompression

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace Hartley

/-- A continuous one-dimensional Hartley polynomial attains its essential
supremum on the physical unit box. The periodic extension is globally bounded
by the same value. -/
theorem joint_top_attained_candidate (f : FinSeq 1) :
    ∃ y ∈ box 1 1, freqNorm 1 ⊤ (jointHartley 1 f) = ENNReal.ofReal ‖jointHartley 1 f y‖ := by
  let G : Frequency 1 → ℂ := jointHartley 1 f
  have hc : Continuous G := (charPoly_continuous_bounded (charPoly_joint f)).1
  have hnon : (box 1 1).Nonempty := ⟨0, by constructor <;> intro j <;> simp [Real.pi_pos.le]⟩
  obtain ⟨y,hy,hmax⟩ := (isCompact_Icc : IsCompact (box 1 1)).exists_isMaxOn hnon hc.norm.continuousOn
  refine ⟨y,hy,le_antisymm ?_ (freq_top_ge_closed_box G hc y hy)⟩
  unfold freqNorm
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  apply Eventually.of_forall
  intro x
  obtain ⟨z,hz,k,hk⟩ := wrap_unit_box x
  rw [hk, charPoly_integer_period (charPoly_joint f)]
  simpa only [← ofReal_norm_eq_enorm] using ENNReal.ofReal_le_ofReal (hmax hz)

/-- Infinity-norm factorization for the actual separable tensor witness. -/
theorem tensorWitness_freqNorm_top_candidate (d : ℕ) (f : FinSeq 1) :
    freqNorm 1 ⊤ (sepHartley 1 (tensorWitness d f)) = (freqNorm 1 ⊤ (jointHartley 1 f))^d := by
  obtain ⟨y,hy,H⟩ := joint_top_attained_candidate f
  let z : Frequency d := fun _ => y 0
  have hz : z ∈ box d 1 := ⟨fun j => hy.1 0,fun j => hy.2 0⟩
  have hconst : (fun _ : Fin 1 => y 0) = y := by
    funext j; rw [show j = 0 from Subsingleton.elim _ _]
  have hc := sep_continuous 1 (by norm_num) (tensorWitness d f) (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero _)
  apply le_antisymm
  · unfold freqNorm
    rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    apply Eventually.of_forall
    intro x
    rw [tensorWitness_transform, ← ofReal_norm_eq_enorm, norm_prod]
    have Hprod (s : Finset (Fin d)) : ENNReal.ofReal (∏ j ∈ s, ‖jointHartley 1 f (fun _ => x j)‖) =
        ∏ j ∈ s, ENNReal.ofReal ‖jointHartley 1 f (fun _ => x j)‖ := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih => rw [Finset.prod_insert hj, Finset.prod_insert hj,
          ENNReal.ofReal_mul (norm_nonneg _), ih]
    rw [Hprod Finset.univ]
    calc
      _ ≤ ∏ _j : Fin d, freqNorm 1 ⊤ (jointHartley 1 f) := by
        apply Finset.prod_le_prod'
        intro j _
        exact charPoly_top_global (charPoly_joint f) (fun _ => x j)
      _ = _ := by simp [freqNorm]
  · have E := freq_top_ge_closed_box (sepHartley 1 (tensorWitness d f)) hc z hz
    rw [tensorWitness_transform, norm_prod] at E
    simp only [z,hconst,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at E
    rw [H, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact E

/-- Transport of a particular norm ratio through the physical scaling, not
merely equality of the two suprema. -/
theorem transform_ratio_physical_candidate {d : ℕ} (T : Targets.Transform d)
    (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞) (hp : 1 ≤ p) (f : FinSeq d)
    (hscale : ∀ g y, T h g y = (h : ℂ)^d * T 1 g (physicalDilation h y))
    (hc : Continuous (T 1 f)) :
    freqNorm h (Targets.conjExp p) (T h f) / seqNorm h p f =
      freqNorm 1 (Targets.conjExp p) (T 1 f) / seqNorm 1 p f := by
  let w : ℝ≥0∞ := ENNReal.ofReal (h^d)
  have hw : w ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hh d))
  have ht : w ≠ ⊤ := ENNReal.ofReal_ne_top
  have hn : ‖(h : ℂ)^d‖ₑ = w := by
    rw [← ofReal_norm_eq_enorm, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have hi : ENNReal.ofReal ((h^d)⁻¹) = w⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (pow_pos hh d)]
  have H : T h f = fun y => (h : ℂ)^d * (T 1 f ∘ physicalDilation h) y := funext (hscale f)
  rw [H, seqNorm_weight h hh]
  have Hn : freqNorm h (Targets.conjExp p)
      (fun y => (h : ℂ)^d * (T 1 f ∘ physicalDilation h) y) =
      w * freqNorm h (Targets.conjExp p) (T 1 f ∘ physicalDilation h) := by
    unfold freqNorm
    rw [← hn]
    simpa [Pi.smul_apply, smul_eq_mul] using eLpNorm_const_smul ((h : ℂ)^d)
      (T 1 f ∘ physicalDilation h) (Targets.conjExp p) (freqMeasure d h)
  rw [Hn, freqNorm_dilation h hh _ _ hc, hi]
  exact transform_weight_cancel w hw ht _ _ ENNReal.toReal_nonneg (reciprocal_conjugate_sum p hp) _ _

/-- All exponent norm ratios for a tensor witness, including p=1. -/
theorem tensor_ratio_exact_unit_candidate (d : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) (hp2 : p ≤ 2) (f : FinSeq 1) :
    freqNorm 1 (Targets.conjExp p) (sepHartley 1 (tensorWitness d f)) / seqNorm 1 p (tensorWitness d f) =
      (freqNorm 1 (Targets.conjExp p) (jointHartley 1 f) / seqNorm 1 p f)^d := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hpt : p ≠ ⊤ := ne_of_lt (hp2.trans_lt (by norm_num))
  have Hdiv (x y : ℝ≥0∞) : (x / y)^d = x^d / y^d := by
    simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
  rw [tensorWitness_seqNorm f p hp0 hpt, Hdiv]
  rcases eq_or_lt_of_le hp with he | hi
  · subst p
    have H : Targets.conjExp 1 = ⊤ := by norm_num [Targets.conjExp]
    rw [H,tensorWitness_freqNorm_top_candidate]
  · have hpi : p⁻¹ < 1 := by simpa using ENNReal.inv_lt_inv.mpr hi
    have hz : (1 : ℝ≥0∞) - p⁻¹ ≠ 0 := ne_of_gt (tsub_pos_of_lt hpi)
    have ht : (1 : ℝ≥0∞) - p⁻¹ ≠ ⊤ := ne_of_lt (tsub_le_self.trans_lt ENNReal.one_lt_top)
    rw [tensorWitness_freqNorm f _ (by simp [Targets.conjExp,ht]) (by simp [Targets.conjExp,hz])]

/-- The entire printed thm:HY-Ht: equality AND attainment by tensoring any
nonzero finite-support extremizer, on the same h-lattice. -/
def Targets.ExactTensorizationAll : Prop := Targets.ExactTensorization ∧
  ∀ (d : ℕ) (h : ℝ) (p : ℝ≥0∞), 0 < d → 0 < h → 1 ≤ p → p ≤ 2 →
    ∀ f : FinSeq 1, f ≠ 0 →
      freqNorm h (Targets.conjExp p) (jointHartley h f) / seqNorm h p f = Targets.C (@jointHartley 1) h p →
      tensorWitness d f ≠ 0 ∧
      freqNorm h (Targets.conjExp p) (sepHartley h (tensorWitness d f)) / seqNorm h p (tensorWitness d f) = Targets.C (@sepHartley d) h p

theorem exact_tensorization_all_candidate : Targets.ExactTensorizationAll := by
  refine ⟨exact_tensorization_candidate, ?_⟩
  intro d h p hd hh hp hp2 f hf he
  refine ⟨tensorWitness_nonzero d f hf, ?_⟩
  have H1 := transform_ratio_physical_candidate (@jointHartley 1) h hh p hp f (joint_physical_scale h)
    (joint_continuous 1 (by norm_num) f (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero f))
  have Hd := transform_ratio_physical_candidate (@sepHartley d) h hh p hp (tensorWitness d f) (sep_physical_scale h)
    (sep_continuous 1 (by norm_num) _ (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero _))
  rw [Hd, tensor_ratio_exact_unit_candidate d p hp hp2 f, ← H1, he,
    (scaling_candidate 1 h p (by norm_num) hh hp hp2).2.1,
    exact_tensorization_candidate d h p hd hh hp hp2]

example : Targets.ExactTensorizationAll := exact_tensorization_all_candidate

end Hartley
