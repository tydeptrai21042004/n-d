import Hartley.Extensions.LaplacianBound
import Hartley.PDEConsequences

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-- The cosine derivative in the exact first-order wave system. -/
theorem wave_cos_system_candidate {d : ℕ} (h c t : ℝ) (hc : 0 < c) (y : Frequency d) :
    HasDerivAt (fun s : ℝ => (waveCosSymbol h c s y).re)
      (-(c^2*omega h y)*(waveSinSymbol h c t y).re) t := by
  have H := wave_cos_derivative_candidate h c t y
  by_cases E : omega h y = 0
  · simpa [E,waveSinSymbol] using H
  · have ho : 0 < omega h y := lt_of_le_of_ne (omega_nonnegative h y) (Ne.symm E)
    have hz : c * Real.sqrt (omega h y) ≠ 0 := (mul_pos hc (Real.sqrt_pos.2 ho)).ne'
    convert H using 1
    simp only [waveSinSymbol,E,if_false,Complex.ofReal_re]
    have P : (c * Real.sqrt (omega h y))^2 = c^2 * omega h y := by
      rw [mul_pow,Real.sq_sqrt ho.le]
    rw [← P]
    field_simp [hz] <;> ring

/-- The multiplier satisfies the wave ODE, including its zero-frequency branch. -/
theorem wave_sin_second_derivative_candidate {d : ℕ} (h c t : ℝ) (hc : 0 < c) (y : Frequency d) :
    HasDerivAt (fun s : ℝ => deriv (fun u : ℝ => (waveSinSymbol h c u y).re) s)
      (-(c^2*omega h y)*(waveSinSymbol h c t y).re) t := by
  have E : (fun s : ℝ => deriv (fun u : ℝ => (waveSinSymbol h c u y).re) s) =
      fun s => (waveCosSymbol h c s y).re := by
    funext s
    exact (wave_sin_derivative_candidate h c s hc y).deriv
  rw [E]
  exact wave_cos_system_candidate h c t hc y

end Hartley
