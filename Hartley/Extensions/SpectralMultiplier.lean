import Hartley.PDEConsequences
import Hartley.TensorExtremizers

open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Hartley

/-- The physical measure is supported on the actual closed frequency box. -/
theorem physical_ae_box_v41_candidate (d : ℕ) (h : ℝ) :
    ∀ᵐ y ∂freqMeasure d h, y ∈ box d h := by
  have H : ∀ᵐ y ∂(volume.restrict (box d h)), y ∈ box d h :=
    ae_restrict_mem measurableSet_Icc
  unfold freqMeasure
  have hw : ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  exact (ae_smul_measure_iff hw).2 H

/-- A nonvanishing continuous Hartley symbol has a strictly positive uniform
spectral gap on the physical box. The statement uses the actual transform. -/
theorem hartley_resolvent_gap_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (K : Seq d)
    (hK : SeqMem h 1 K) (z : ℂ) (hz : z ∉ jointHartley h K '' box d h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ box d h, δ ≤ ‖jointHartley h K y-z‖ := by
  have hc : Continuous (fun y => ‖jointHartley h K y-z‖) :=
    ((joint_continuous h hh K hK).sub continuous_const).norm
  have hnon : (box d h).Nonempty := by
    refine ⟨0,⟨?_,?_⟩⟩
    · intro j; change -Real.pi/h ≤ 0; exact div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) hh.le
    · intro j; change 0 ≤ Real.pi/h; positivity
  obtain ⟨y,hy,hmin⟩ := (isCompact_Icc : IsCompact (box d h)).exists_isMinOn hnon hc.continuousOn
  refine ⟨‖jointHartley h K y-z‖,norm_pos_iff.mpr ?_,?_⟩
  · intro E
    exact hz ⟨y,hy,sub_eq_zero.mp E⟩
  · intro x hx
    exact hmin hx

/-- Norm bound for a bounded measurable multiplier on the physical L² space.
The pointwise bound need hold only on the physical box. -/
theorem physical_multiplier_bound_v41_candidate {d : ℕ} (h : ℝ) (A G : Frequency d → ℂ)
    (M : ℝ) (hM : 0 ≤ M) (hA : ∀ y ∈ box d h, ‖A y‖ ≤ M) :
    freqNorm h 2 (fun y => A y*G y) ≤ ENNReal.ofReal M * freqNorm h 2 G := by
  unfold freqNorm
  have B : eLpNorm (fun y => A y*G y) 2 (freqMeasure d h) ≤
      eLpNorm (fun y => (M:ℂ)*G y) 2 (freqMeasure d h) := by
    apply eLpNorm_mono_ae
    filter_upwards [physical_ae_box_v41_candidate d h] with y hy
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hA y hy) (norm_nonneg _)
  refine B.trans_eq ?_
  simpa [Pi.smul_apply,smul_eq_mul,← ofReal_norm_eq_enorm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM] using
    (eLpNorm_const_smul (M:ℂ) G 2 (freqMeasure d h))

/-- The reciprocal symbol gives an actual bounded inverse on the frequency
function space, up to almost-everywhere equality. This does not assert the
unproved operator conjugacy or identify the whole spectrum. -/
theorem hartley_resolvent_frequency_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (K : Seq d)
    (hK : SeqMem h 1 K) (z : ℂ) (hz : z ∉ jointHartley h K '' box d h)
    (G : Frequency d → ℂ) (hG : MemLp G 2 (freqMeasure d h)) :
    ∃ δ : ℝ, 0 < δ ∧
      MemLp (fun y => (jointHartley h K y-z)⁻¹*G y) 2 (freqMeasure d h) ∧
      freqNorm h 2 (fun y => (jointHartley h K y-z)⁻¹*G y) ≤ ENNReal.ofReal δ⁻¹ * freqNorm h 2 G ∧
      (fun y => (jointHartley h K y-z)*((jointHartley h K y-z)⁻¹*G y)) =ᵐ[freqMeasure d h] G ∧
      (fun y => (jointHartley h K y-z)⁻¹*((jointHartley h K y-z)*G y)) =ᵐ[freqMeasure d h] G := by
  obtain ⟨δ,hδ,hgap⟩ := hartley_resolvent_gap_candidate h hh K hK z hz
  have hb (y : Frequency d) (hy : y ∈ box d h) : ‖(jointHartley h K y-z)⁻¹‖ ≤ δ⁻¹ := by
    rw [norm_inv]
    exact (inv_le_inv₀ (hδ.trans_le (hgap y hy)) hδ).2 (hgap y hy)
  have H := physical_multiplier_bound_v41_candidate h (fun y => (jointHartley h K y-z)⁻¹) G δ⁻¹ (by positivity) hb
  have hm : Measurable (fun y => (jointHartley h K y-z)⁻¹) :=
    ((joint_continuous h hh K hK).sub continuous_const).measurable.inv
  refine ⟨δ,hδ,⟨hm.aestronglyMeasurable.mul hG.1,?_⟩,H,?_,?_⟩
  · exact H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG.2)
  · filter_upwards [physical_ae_box_v41_candidate d h] with y hy
    have hn : jointHartley h K y-z ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hgap y hy))
    rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  · filter_upwards [physical_ae_box_v41_candidate d h] with y hy
    have hn : jointHartley h K y-z ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hgap y hy))
    rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]

end Hartley
