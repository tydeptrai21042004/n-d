import Hartley.Extensions.LaplacianShift
import Hartley.MultiplierBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open scoped BigOperators
namespace Hartley

/-- Uniform estimate for the actual difference operator, without assuming
finite support. The full weighted lp operator estimate is a separate step. -/
theorem laplacian_uniform_bound_candidate {d : ℕ} (h M : ℝ) (hh : 0 < h) (_hM : 0 ≤ M)
    (f : Seq d) (hf : ∀ n, ‖f n‖ ≤ M) (n : Lattice d) :
    ‖laplacian h f n‖ ≤ (4*(d:ℝ)/h^2)*M := by
  unfold laplacian
  rw [norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  have H (j : Fin d) : ‖f (n+basisVec j)+f (n-basisVec j)-2*f n‖ ≤ 4*M := by
    calc
      _ ≤ ‖f (n+basisVec j)+f (n-basisVec j)‖ + ‖2*f n‖ := norm_sub_le _ _
      _ ≤ (‖f (n+basisVec j)‖+‖f (n-basisVec j)‖)+‖2*f n‖ := by
        exact add_le_add_right (norm_add_le _ _) _
      _ ≤ 4*M := by
        rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
        linarith [hf (n+basisVec j),hf (n-basisVec j),hf n]
  calc
    _ ≤ h⁻¹^2 * ∑ j : Fin d, ‖f (n+basisVec j)+f (n-basisVec j)-2*f n‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ h⁻¹^2 * ∑ _j : Fin d, 4*M :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => H j)) (by positivity)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp [hh.ne']

/-- The true heat symbol solves its scalar ODE (real component). -/
theorem heat_symbol_derivative_candidate {d : ℕ} (h t : ℝ) (y : Frequency d) :
    HasDerivAt (fun s : ℝ => (heatSymbol h s y).re)
      (-omega h y * (heatSymbol h t y).re) t := by
  have H : HasDerivAt (fun s : ℝ => -s*omega h y) (-omega h y) t := by
    convert ((hasDerivAt_id t).neg.mul_const (omega h y)) using 1 <;> ring
  simp only [heatSymbol, Complex.ofReal_re]
  convert H.exp using 1 <;> ring

/-- Initial values and derivative relations of the actual wave multipliers.
The zero-frequency branch is included explicitly. -/
theorem wave_symbol_initial_candidate {d : ℕ} (h c : ℝ) (y : Frequency d) :
    waveCosSymbol h c 0 y = 1 ∧ waveSinSymbol h c 0 y = 0 := by
  constructor
  · simp [waveCosSymbol]
  · by_cases E : omega h y = 0 <;> simp [waveSinSymbol,E]

theorem wave_cos_derivative_candidate {d : ℕ} (h c t : ℝ) (y : Frequency d) :
    HasDerivAt (fun s : ℝ => (waveCosSymbol h c s y).re)
      (-(c*Real.sqrt (omega h y))*Real.sin (c*t*Real.sqrt (omega h y))) t := by
  have H : HasDerivAt (fun s : ℝ => c*s*Real.sqrt (omega h y)) (c*Real.sqrt (omega h y)) t := by
    convert (((hasDerivAt_id t).const_mul c).mul_const (Real.sqrt (omega h y))) using 1 <;> ring
  simp only [waveCosSymbol, Complex.ofReal_re]
  convert H.cos using 1 <;> ring

theorem wave_sin_derivative_candidate {d : ℕ} (h c t : ℝ) (hc : 0 < c) (y : Frequency d) :
    HasDerivAt (fun s : ℝ => (waveSinSymbol h c s y).re) (waveCosSymbol h c t y).re t := by
  by_cases E : omega h y = 0
  · simpa [waveSinSymbol,waveCosSymbol,E] using hasDerivAt_id t
  · have ho : 0 < omega h y := lt_of_le_of_ne (omega_nonnegative h y) (Ne.symm E)
    have hz : c*Real.sqrt (omega h y) ≠ 0 := (mul_pos hc (Real.sqrt_pos.2 ho)).ne'
    have H : HasDerivAt (fun s : ℝ => c*s*Real.sqrt (omega h y)) (c*Real.sqrt (omega h y)) t := by
      convert (((hasDerivAt_id t).const_mul c).mul_const (Real.sqrt (omega h y))) using 1 <;> ring
    have J := H.sin.div_const (c*Real.sqrt (omega h y))
    simp only [waveSinSymbol, if_neg E, waveCosSymbol, Complex.ofReal_re]
    convert J using 1
    field_simp [hz]

end Hartley
