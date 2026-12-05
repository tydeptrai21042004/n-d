import Hartley.SpectralReduction

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-- A heat solution starts at the exact lattice input for all sequences. -/
theorem heat_initial_candidate {d : ℕ} (h κ : ℝ) (hh : 0 < h) (f : Seq d) :
    heatSolution h κ f 0 = f := by
  simp only [heatSolution, mul_zero, heatKernel, if_true]
  exact convF_delta_left h hh f

/-- Once the heat kernel l1 mass is established, the contraction follows on
all manuscript spaces (including infinity) without an l∞ density claim. -/
theorem heat_contraction_from_kernel_candidate {d : ℕ} (h κ t : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (f : Seq d) (hf : SeqMem h p f)
    (hk : SeqMem h 1 (heatKernel (d := d) h (κ*t)))
    (hm : seqNorm h 1 (heatKernel (d := d) h (κ*t)) = 1) :
    SeqMem h p (heatSolution h κ f t) ∧ seqNorm h p (heatSolution h κ f t) ≤ seqNorm h p f := by
  have ha : Targets.YoungAdmissible 1 p p := by
    exact ⟨le_rfl,hp,hp,by simp⟩
  have H := fourier_young_bound h hh 1 p p ha _ f hk hf
  rw [hm, one_mul] at H
  exact ⟨⟨(measurable_of_countable _).aestronglyMeasurable,H.trans_lt hf.2⟩, H⟩

/-- Mass conservation follows from exact Fourier factorization and normalized
heat-kernel mass, not numerical truncation of the infinite lattice. -/
theorem heat_mass_from_kernel_candidate {d : ℕ} (h κ t : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 1 f)
    (hk : SeqMem h 1 (heatKernel (d := d) h (κ*t)))
    (hm : (h : ℂ)^d * (∑' n, heatKernel (d := d) h (κ*t) n) = 1) :
    (h : ℂ)^d * (∑' n, heatSolution h κ f t n) = (h : ℂ)^d * (∑' n, f n) := by
  unfold heatSolution
  rw [convF_mass h hh _ f hk hf, hm, one_mul]

/-- Norm consequence of the two wave multiplier estimates. The exact L2
transform and convolution multiplier bridges remain separate obligations. -/
theorem wave_frequency_bound_candidate {d : ℕ} (h c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t)
    (F G : Frequency d → ℂ) (hF : AEStronglyMeasurable F (freqMeasure d h))
    (hG : AEStronglyMeasurable G (freqMeasure d h)) :
    freqNorm h 2 (fun y => waveCosSymbol h c t y * F y + waveSinSymbol h c t y * G y) ≤
      freqNorm h 2 F + ENNReal.ofReal t * freqNorm h 2 G := by
  have hcos : Continuous (waveCosSymbol (d := d) h c t) := by unfold waveCosSymbol omega; fun_prop
  have hsin : Measurable (waveSinSymbol (d := d) h c t) := by
    have hω : Continuous (omega (d := d) h) := by
      unfold omega
      fun_prop
    have hz : MeasurableSet {y : Frequency d | omega h y = 0} :=
      hω.measurable (measurableSet_singleton (0 : ℝ))
    unfold waveSinSymbol
    apply Measurable.ite hz measurable_const
    unfold omega
    fun_prop
  have A := hcos.aestronglyMeasurable.mul hF
  have B := hsin.aestronglyMeasurable.mul hG
  unfold freqNorm
  refine (eLpNorm_add_le A B (by norm_num)).trans (add_le_add ?_ ?_)
  · apply eLpNorm_mono_ae
    apply Filter.Eventually.of_forall
    intro y
    change ‖waveCosSymbol h c t y * F y‖ ≤ ‖F y‖
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_right (wave_cos_symbol_bound h c t y) (norm_nonneg (F y))
  · have H : eLpNorm (fun y => waveSinSymbol h c t y * G y) 2 (freqMeasure d h) ≤
        eLpNorm (fun y => (t : ℂ) * G y) 2 (freqMeasure d h) := by
      apply eLpNorm_mono_ae
      apply Filter.Eventually.of_forall
      intro y
      change ‖waveSinSymbol h c t y * G y‖ ≤ ‖(t : ℂ) * G y‖
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_right (wave_sin_symbol_bound h c t hc ht y) (norm_nonneg (G y))
    refine H.trans_eq ?_
    simpa [Pi.smul_apply, smul_eq_mul, ← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] using
      (eLpNorm_const_smul (t : ℂ) G 2 (freqMeasure d h))

end Hartley
