import Hartley.FrequencyMeasure
import Hartley.TransformCompression

open MeasureTheory
open scoped BigOperators ENNReal Topology
namespace Hartley

noncomputable def circleInterval : Measure ℝ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume.restrict (Set.Icc (-Real.pi) Real.pi)

theorem circleInterval_mass : circleInterval Set.univ = 1 := by
  have hp : 0 < 2 * Real.pi := by positivity
  unfold circleInterval
  rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc, smul_eq_mul]
  have H : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [H, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one]

/-- The normalized d-dimensional box has the same marginal on every coordinate. -/
theorem freqMeasure_eval {d : ℕ} (j : Fin (d+1)) :
    Measure.map (fun y : Frequency (d+1) => y j) (freqMeasure (d+1) 1) = circleInterval := by
  classical
  let m : Measure ℝ := volume.restrict (Set.Icc (-Real.pi) Real.pi)
  have hm : m Set.univ = ENNReal.ofReal (2 * Real.pi) := by
    unfold m
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    congr 1
    ring
  have Hbox : box (d+1) 1 = Set.univ.pi (fun _ : Fin (d+1) => Set.Icc (-Real.pi) Real.pi) := by
    ext y
    simp [box, Set.mem_Icc, Set.mem_pi, Pi.le_def, forall_and]
  have Hr : (volume : Measure (Frequency (d+1))).restrict (box (d+1) 1) =
      Measure.pi (fun _ : Fin (d+1) => m) := by
    rw [Hbox]
    exact Measure.restrict_pi_pi (fun _ : Fin (d+1) => (volume : Measure ℝ)) _
  unfold freqMeasure circleInterval
  rw [Measure.map_smul, Hr]
  change ENNReal.ofReal (((2 * Real.pi) ^ (d+1))⁻¹) •
    Measure.map (Function.eval j) (Measure.pi (fun _ : Fin (d+1) => m)) = _
  rw [Measure.pi_map_eval, smul_smul]
  simp only [hm, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  have hp : 0 < 2 * Real.pi := by positivity
  have H : ENNReal.ofReal (((2 * Real.pi) ^ (d+1))⁻¹) *
      (ENNReal.ofReal (2 * Real.pi))^d = ENNReal.ofReal ((2 * Real.pi)⁻¹) := by
    rw [← ENNReal.ofReal_pow hp.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hp.le _))]
    congr 1
    rw [pow_succ]
    field_simp [hp.ne']
  rw [H]

/-- Projection onto the actual one-dimensional lattice frequency type. -/
def axisFrequency (d : ℕ) (y : Frequency (d+1)) : Frequency 1 := fun _ => y 0

theorem axisFrequency_preserving (d : ℕ) :
    MeasurePreserving (axisFrequency d) (freqMeasure (d+1) 1) (freqMeasure 1 1) := by
  have he (k : ℕ) : Measurable (fun y : Frequency (k+1) => y 0) := measurable_pi_apply _
  have hc : Measurable (fun t : ℝ => (fun _ : Fin 1 => t)) := measurable_pi_lambda _ (fun _ => measurable_id)
  refine ⟨hc.comp (he d), ?_⟩
  have H (k : ℕ) : Measure.map (axisFrequency k) (freqMeasure (k+1) 1) =
      Measure.map (fun t : ℝ => (fun _ : Fin 1 => t)) circleInterval := by
    rw [← freqMeasure_eval (0 : Fin (k+1)), Measure.map_map hc (he k)]
    rfl
  rw [H d, ← H 0]
  have hid : axisFrequency 0 = id := by
    funext y j
    have hj : j = 0 := Subsingleton.elim _ _
    simp [axisFrequency, hj]
  rw [hid, Measure.map_id]

theorem axis_frequency_norm (d : ℕ) (q : ℝ≥0∞) (f : FinSeq 1) :
    freqNorm 1 q (jointHartley 1 (transformPush (axisOne d) f)) = freqNorm 1 q (jointHartley 1 f) := by
  have H : jointHartley 1 (transformPush (axisOne d) f) = jointHartley 1 f ∘ axisFrequency d := by
    funext y
    exact axisOne_joint_actual d f y
  have hc := joint_continuous 1 (by norm_num) f (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero f)
  rw [H]
  exact (eLpNorm_comp_measurePreserving (p := q) hc.aestronglyMeasurable (axisFrequency_preserving d)).symm

/-- Reverse sharp-constant inequality, now with the product-measure bridge. -/
theorem joint_constant_reverse_weighted (d : ℕ) (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    Targets.C (@jointHartley 1) 1 p ≤ Targets.C (@jointHartley (d+1)) h p := by
  rw [(scaling_candidate (d+1) h p (by omega) hh hp hp2).2.1]
  exact joint_constant_unit_backward d p (ne_of_gt (zero_lt_one.trans_le hp))
    (axis_frequency_norm d (Targets.conjExp p))

/-- Only the forward frequency norm convergence is still an explicit premise. -/
theorem joint_dimension_from_norm_limit
    (hlim : ∀ (d : ℕ) (p : ℝ≥0∞), 1 ≤ p → p ≤ 2 → ∀ f : FinSeq (d+1), f ≠ 0 →
      Filter.Tendsto (fun N : ℕ => freqNorm 1 (Targets.conjExp p)
        (jointHartley 1 (transformPush (encodeOne (N : ℤ)) f))) Filter.atTop
        (𝓝 (freqNorm 1 (Targets.conjExp p) (jointHartley 1 f)))) :
    Targets.JointDimensionInvariance := by
  intro d h p hd hh hp hp2
  cases d with
  | zero => omega
  | succ d =>
    apply le_antisymm _ (joint_constant_reverse_weighted d h hh p hp hp2)
    rw [(scaling_candidate (d+1) h p (by omega) hh hp hp2).2.1]
    exact joint_constant_unit_forward d p (ne_of_gt (zero_lt_one.trans_le hp)) (hlim d p hp hp2)

end Hartley
