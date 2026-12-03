import Hartley.Extensions.SpectralMultiplier
import Hartley.MultiplierBounds

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-- Both bounds in the manuscript's heat semigroup estimate, on the actual
physical frequency L2 space, before transporting through Fourier inversion. -/
theorem heat_frequency_two_sided_candidate {d : ℕ} (h t : ℝ) (ht : 0 ≤ t)
    (G : Frequency d → ℂ) :
    ENNReal.ofReal (Real.exp (-4*(d:ℝ)*t/h^2))*freqNorm h 2 G ≤
      freqNorm h 2 (fun y => heatSymbol h t y*G y) ∧
    freqNorm h 2 (fun y => heatSymbol h t y*G y) ≤ freqNorm h 2 G := by
  let c := Real.exp (-4*(d:ℝ)*t/h^2)
  have hc : 0 < c := Real.exp_pos _
  constructor
  · have E : freqNorm h 2 (fun y => (c:ℂ)*G y) = ENNReal.ofReal c*freqNorm h 2 G := by
      unfold freqNorm
      simpa [Pi.smul_apply,smul_eq_mul,← ofReal_norm_eq_enorm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc] using
        (eLpNorm_const_smul (c:ℂ) G 2 (freqMeasure d h))
    change ENNReal.ofReal c*freqNorm h 2 G ≤ _
    rw [← E]
    unfold freqNorm
    apply eLpNorm_mono_ae
    apply Filter.Eventually.of_forall
    intro y
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    exact mul_le_mul_of_nonneg_right (heat_symbol_norm_bounds h t ht y).1 (norm_nonneg _)
  · simpa using physical_multiplier_bound_v41_candidate h (heatSymbol h t) G 1 (by norm_num)
      (fun y _ => (heat_symbol_norm_bounds h t ht y).2)

/-- The actual frequency heat evolution preserves L2. -/
theorem heat_frequency_mem_candidate {d : ℕ} (h t : ℝ) (ht : 0 ≤ t)
    (G : Frequency d → ℂ) (hG : MemLp G 2 (freqMeasure d h)) :
    MemLp (fun y => heatSymbol h t y*G y) 2 (freqMeasure d h) := by
  have hsym : Continuous (heatSymbol (d := d) h t) := by unfold heatSymbol omega; fun_prop
  exact ⟨hsym.aestronglyMeasurable.mul hG.1,
    (heat_frequency_two_sided_candidate h t ht G).2.trans_lt hG.2⟩

/-- Exact semigroup identity on the physical frequency functions. -/
theorem heat_frequency_semigroup_candidate {d : ℕ} (h s t : ℝ) (G : Frequency d → ℂ) :
    (fun y => heatSymbol h (s+t) y*G y) =
      fun y => heatSymbol h s y*(heatSymbol h t y*G y) := by
  funext y
  rw [heat_symbol_semigroup,mul_assoc]

end Hartley
