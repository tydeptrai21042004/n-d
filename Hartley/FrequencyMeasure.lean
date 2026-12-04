import Hartley.SeparableConvolution
import Hartley.YoungScaling
import Hartley.UniformTransforms

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-- Physical change of variables y ↦ h y, on the actual frequency box. -/
def physicalDilation {d : ℕ} (h : ℝ) (y : Frequency d) : Frequency d :=
  fun j => h * y j

theorem physicalDilation_continuous {d : ℕ} (h : ℝ) :
    Continuous (physicalDilation (d := d) h) := by
  unfold physicalDilation
  fun_prop

theorem physicalDilation_preimage_box {d : ℕ} (h : ℝ) (hh : 0 < h) :
    physicalDilation (d := d) h ⁻¹' box d 1 = box d h := by
  ext y
  change ((∀ j, -Real.pi / 1 ≤ h * y j) ∧ (∀ j, h * y j ≤ Real.pi / 1)) ↔
    ((∀ j, -Real.pi / h ≤ y j) ∧ (∀ j, y j ≤ Real.pi / h))
  simp only [div_one]
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨fun j => (div_le_iff₀ hh).2 (by simpa [mul_comm] using hl j),
      fun j => (le_div_iff₀ hh).2 (by simpa [mul_comm] using hu j)⟩
  · rintro ⟨hl,hu⟩
    exact ⟨fun j => by simpa [mul_comm] using (div_le_iff₀ hh).1 (hl j),
      fun j => by simpa [mul_comm] using (le_div_iff₀ hh).1 (hu j)⟩

theorem physicalDilation_map_volume {d : ℕ} (h : ℝ) (hh : 0 < h) :
    Measure.map (physicalDilation (d := d) h) volume =
      ENNReal.ofReal ((h^d)⁻¹) • volume := by
  classical
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun _ => h)
  have hd : M.det = h^d := by simp [M, Matrix.det_diagonal]
  have hn : M.det ≠ 0 := by rw [hd]; exact pow_ne_zero _ hh.ne'
  have hfun : (Matrix.toLin' M : Frequency d → Frequency d) = physicalDilation h := by
    funext y j
    change Matrix.toLin' M y j = h * y j
    rw [Matrix.toLin'_apply]
    change (∑ k, M j k * y k) = h * y j
    rw [Finset.sum_eq_single j]
    · simp [M]
    · intro k _ hk
      rw [show M j k = 0 from Matrix.diagonal_apply_ne _ hk.symm, zero_mul]
    · simp
  have H := Real.map_matrix_volume_pi_eq_smul_volume_pi hn
  rw [hfun, hd, abs_of_pos (inv_pos.mpr (pow_pos hh d))] at H
  exact H

/-- The manuscript normalization is not probability normalization for h ≠ 1. -/
theorem freqMeasure_dilation {d : ℕ} (h : ℝ) (hh : 0 < h) :
    Measure.map (physicalDilation (d := d) h) (freqMeasure d h) =
      ENNReal.ofReal ((h^d)⁻¹) • freqMeasure d 1 := by
  have hm := (physicalDilation_continuous (d := d) h).measurable
  have hb : MeasurableSet (box d 1) := isClosed_Icc.measurableSet
  have H : Measure.map (physicalDilation (d := d) h) (volume.restrict (box d h)) =
      (Measure.map (physicalDilation (d := d) h) volume).restrict (box d 1) := by
    rw [Measure.restrict_map hm hb, physicalDilation_preimage_box h hh]
  unfold freqMeasure
  rw [Measure.map_smul, H, physicalDilation_map_volume h hh, Measure.restrict_smul]
  rw [smul_comm]

/-- Norm scaling holds for continuous functions, including the infinity endpoint. -/
theorem freqNorm_dilation {d : ℕ} (h : ℝ) (hh : 0 < h) (q : ℝ≥0∞)
    (G : Frequency d → ℂ) (hG : Continuous G) :
    freqNorm h q (G ∘ physicalDilation h) =
      (ENNReal.ofReal ((h^d)⁻¹)) ^ (Targets.reciprocal q) * freqNorm 1 q G := by
  have hm := (physicalDilation_continuous (d := d) h).measurable
  have H := eLpNorm_map_measure (p := q) (μ := freqMeasure d h)
    hG.aestronglyMeasurable hm.aemeasurable
  rw [freqMeasure_dilation h hh] at H
  unfold freqNorm Targets.reciprocal
  rw [← H, eLpNorm_smul_measure_of_ne_zero
    (ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hh d))))]
  simp [one_div, smul_eq_mul]

theorem reciprocal_conjugate_sum (p : ℝ≥0∞) (hp : 1 ≤ p) :
    Targets.reciprocal p + Targets.reciprocal (Targets.conjExp p) = 1 := by
  have hi : p⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hp
  have hj : 1 - p⁻¹ ≤ (1 : ℝ≥0∞) := tsub_le_self
  have H : p⁻¹ + (1 - p⁻¹) = (1 : ℝ≥0∞) := by
    rw [add_comm, tsub_add_cancel_of_le hi]
  have E := congrArg ENNReal.toReal H
  rw [ENNReal.toReal_add (ne_of_lt (hi.trans_lt ENNReal.one_lt_top))
    (ne_of_lt (hj.trans_lt ENNReal.one_lt_top))] at E
  simpa [Targets.reciprocal, Targets.conjExp] using E

/-- Scalar cancellation for the h^d factor in the actual transform formula. -/
theorem transform_weight_cancel (w : ℝ≥0∞) (hw : w ≠ 0) (ht : w ≠ ⊤)
    (u v : ℝ) (hu : 0 ≤ u) (he : u + v = 1) (A B : ℝ≥0∞) :
    (w * (w⁻¹ ^ v * A)) / (w ^ u * B) = A / B := by
  have hpow : w * w⁻¹ ^ v = w ^ u := by
    calc
      w * w⁻¹ ^ v = w ^ (1 : ℝ) * w ^ (-v) := by
        rw [ENNReal.rpow_one, ENNReal.rpow_neg, ENNReal.inv_rpow]
      _ = w ^ (1-v) := by rw [← ENNReal.rpow_add _ _ hw ht]; congr 1
      _ = w ^ u := by congr 1; linarith
  have h0 : w ^ u ≠ 0 := ne_of_gt (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hw) ht)
  have htop : w ^ u ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hu ht
  rw [← mul_assoc, hpow, ENNReal.mul_div_mul_left _ _ h0 htop]

/-- Actual sharp-constant cancellation for any transform with the manuscript
scaling formula and continuous finitely supported transforms at h=1. -/
theorem C_physical_invariant {d : ℕ} (T : Targets.Transform d) (h : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (hscale : ∀ f y, T h f y = (h : ℂ)^d * T 1 f (physicalDilation h y))
    (hcont : ∀ f : FinSeq d, Continuous (T 1 f)) :
    Targets.C T h p = Targets.C T 1 p := by
  let w : ℝ≥0∞ := ENNReal.ofReal (h^d)
  have hw : w ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hh d))
  have ht : w ≠ ⊤ := ENNReal.ofReal_ne_top
  have hn : ‖(h : ℂ)^d‖ₑ = w := by
    rw [← ofReal_norm_eq_enorm, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have hi : ENNReal.ofReal ((h^d)⁻¹) = w⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (pow_pos hh d)]
  unfold Targets.C
  congr 1
  funext f
  have H : T h f.val = fun y => (h : ℂ)^d * (T 1 f.val ∘ physicalDilation h) y :=
    funext (hscale f.val)
  rw [H, seqNorm_weight h hh]
  have Hn : freqNorm h (Targets.conjExp p)
      (fun y => (h : ℂ)^d * (T 1 f.val ∘ physicalDilation h) y) =
      w * freqNorm h (Targets.conjExp p) (T 1 f.val ∘ physicalDilation h) := by
    unfold freqNorm
    rw [← hn]
    simpa [Pi.smul_apply, smul_eq_mul] using eLpNorm_const_smul ((h : ℂ)^d)
      (T 1 f.val ∘ physicalDilation h) (Targets.conjExp p) (freqMeasure d h)
  rw [Hn, freqNorm_dilation h hh _ _ (hcont f.val), hi]
  exact transform_weight_cancel w hw ht _ _ ENNReal.toReal_nonneg (reciprocal_conjugate_sum p hp) _ _

/-- Candidate for the complete original scaling target, for all three transforms. -/
theorem scaling_candidate : Targets.Scaling := by
  intro d h p _hd hh hp _hp2
  have hm (f : FinSeq d) : SeqMem 1 1 f := finsupp_seqMem 1 (by norm_num) 1 one_ne_zero f
  exact ⟨C_physical_invariant fourier h hh p hp (fourier_physical_scale h)
      (fun f => fourier_continuous 1 (by norm_num) f (seqMem_one_summable 1 (by norm_num) f (hm f))),
    C_physical_invariant jointHartley h hh p hp (joint_physical_scale h)
      (fun f => joint_continuous 1 (by norm_num) f (hm f)),
    C_physical_invariant sepHartley h hh p hp (sep_physical_scale h)
      (fun f => sep_continuous 1 (by norm_num) f (hm f))⟩

end Hartley
