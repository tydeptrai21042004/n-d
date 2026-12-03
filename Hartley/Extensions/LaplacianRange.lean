import Hartley.MultiplierBounds

open scoped BigOperators
namespace Hartley

/-! Exact pointwise range of the physical Laplacian symbol, as used in
`thm:symbol`. This is not yet the essential range or operator spectrum. -/

theorem omega_zero_candidate {d : ℕ} (h : ℝ) : omega h (0 : Frequency d) = 0 := by
  simp [omega]

theorem omega_continuous_candidate {d : ℕ} (h : ℝ) : Continuous (omega (d := d) h) := by
  unfold omega
  fun_prop

/-- The upper endpoint is attained at the corner of the actual physical box. -/
theorem omega_corner_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) :
    omega h (fun _ : Fin d => Real.pi/h) = 4*(d : ℝ)/h^2 := by
  have E : h*(Real.pi/h)/2 = Real.pi/2 := by field_simp [hh.ne']
  simp [omega,E,Real.sin_pi_div_two] <;> ring

end Hartley
