import Hartley.Extensions.EndpointCompletion

namespace Hartley

/-- Scalar ratios appearing in the manuscript's concentrating witnesses.
These do not assert that the corresponding polynomial witnesses have been
constructed in Lean. -/
noncomputable def endpointRho (x : ℝ) : ℝ :=
  1 + (2*x*(2*x-1))/((2*x+1)*(2*x+2))

theorem endpointRho_gap_candidate (x : ℝ) (hx : 1 ≤ x) :
    2-endpointRho x = (8*x+2)/((2*x+1)*(2*x+2)) := by
  unfold endpointRho
  have A : 0 < 2*x+1 := by linarith
  have B : 0 < 2*x+2 := by linarith
  field_simp [A.ne',B.ne'] <;> ring

theorem endpointRho_strict_candidate (x : ℝ) (hx : 1 ≤ x) : endpointRho x < 2 := by
  have H := endpointRho_gap_candidate x hx
  have P : 0 < (8*x+2)/((2*x+1)*(2*x+2)) := by
    apply div_pos
    · linarith
    · exact mul_pos (by linarith) (by linarith)
  linarith

theorem endpointRho_error_candidate (x : ℝ) (hx : 1 ≤ x) :
    2-endpointRho x ≤ 2/x := by
  rw [endpointRho_gap_candidate x hx]
  have A : 0 < x := by linarith
  have B : 0 < (2*x+1)*(2*x+2) := mul_pos (by linarith) (by linarith)
  apply (div_le_div_iff₀ B A).2
  nlinarith

theorem endpoint_eta_gap_candidate (x : ℝ) (hx : 1 ≤ x) :
    1-2*x/(2*x+1) = 1/(2*x+1) := by
  have A : 0 < 2*x+1 := by linarith
  field_simp [A.ne'] <;> ring

end Hartley
