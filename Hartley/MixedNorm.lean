import Hartley.TensorWitness

open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Hartley

/-- Minkowski for a finite family of genuine scalar functions, with no
assumption that the underlying measure is finite. -/
theorem finite_real_minkowski {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) (r : ℝ≥0∞) (hr : 1 ≤ r) (s : Finset I)
    (G : I → X → ℝ) (hG : ∀ i, AEStronglyMeasurable (G i) μ) :
    eLpNorm (fun x => ∑ i ∈ s, G i x) r μ ≤ ∑ i ∈ s, eLpNorm (G i) r μ := by
  classical
  have hm (t : Finset I) : AEStronglyMeasurable (fun x => ∑ i ∈ t, G i x) μ := by
    induction t using Finset.induction_on with
    | empty => simpa using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : X => (0 : ℝ)) μ)
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hG i).add ih
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (eLpNorm_add_le (hG i) (hm s) hr).trans (add_le_add_left ih _)

/-- The exact mixed-norm interchange in thm:HY-Ht, in its p-th power form.
The equality r * ofReal p = q is left explicit so this lemma also applies
at q = infinity. -/
theorem mixed_norm_power_candidate {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) (r q : ℝ≥0∞) (p : ℝ) (hp : 0 < p) (hr : 1 ≤ r)
    (he : r * ENNReal.ofReal p = q) (s : Finset I)
    (G : I → X → ℂ) (hG : ∀ i, AEStronglyMeasurable (G i) μ) :
    eLpNorm (fun x => ∑ i ∈ s, ‖G i x‖ ^ p) r μ ≤
      ∑ i ∈ s, (eLpNorm (G i) q μ)^p := by
  have hm (i : I) : AEStronglyMeasurable (fun x => ‖G i x‖ ^ p) μ :=
    (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable (hG i).norm
  refine (finite_real_minkowski μ r hr s _ hm).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i hi
  rw [eLpNorm_norm_rpow (p := r) (μ := μ) (G i) hp, he]

/-- Independent upper-bound packaging. The missing slice/measure induction is
an explicit premise, not a hidden assertion. -/
theorem tensorization_from_slice_bound_candidate
    (hupper : ∀ (d : ℕ) (p : ℝ≥0∞), 0 < d → 1 < p → p < 2 →
      ∀ f : FinSeq d, freqNorm 1 (Targets.conjExp p) (sepHartley 1 f) ≤
        (Targets.C (@jointHartley 1) 1 p)^d * seqNorm 1 p f) :
    Targets.ExactTensorization := by
  intro d h p hd hh hp hp2
  rcases eq_or_lt_of_le hp with he | hi
  · subst p; exact tensorization_one_candidate d h hd hh
  rcases eq_or_lt_of_le hp2 with he | hlt
  · subst p
    rw [(C_two_all_candidate d h hd hh).2.2,
      (C_two_all_candidate 1 1 (by norm_num) (by norm_num)).2.1, one_pow]
  apply le_antisymm _ (tensor_constant_lower_candidate d h p hd hh hp hp2)
  rw [(scaling_candidate d h p hd hh hp hp2).2.2]
  change (⨆ f : {f : FinSeq d // f ≠ 0}, freqNorm 1 (Targets.conjExp p) (sepHartley 1 f.val) / seqNorm 1 p f.val) ≤ (Targets.C (@jointHartley 1) 1 p)^d
  apply iSup_le
  intro f
  have hn : (f.val : Seq d) ≠ 0 := by
    intro E; apply f.property; ext n; exact congrFun E n
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans hi)
  apply (ENNReal.div_le_iff (seqNorm_ne_zero_of_ne_zero 1 (by norm_num) p hp0 _ hn)
    (finsupp_seqMem 1 (by norm_num) p hp0 f.val).2.ne).2
  exact hupper d p hd hi hlt f.val

end Hartley
