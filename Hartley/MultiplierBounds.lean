import Hartley.Applications

open scoped BigOperators
namespace Hartley

theorem omega_even {d : ℕ} (h : ℝ) (y : Frequency d) : omega h (-y) = omega h y := by
  unfold omega
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [show h * (-y) j / 2 = -(h * y j / 2) by simp only [Pi.neg_apply]; ring, Real.sin_neg, neg_sq]

theorem heat_symbol_semigroup {d : ℕ} (h s t : ℝ) (y : Frequency d) :
    heatSymbol h (s+t) y = heatSymbol h s y * heatSymbol h t y := by
  unfold heatSymbol
  rw [show -(s+t)*omega h y = -s*omega h y + -t*omega h y by ring,
    Real.exp_add, Complex.ofReal_mul]

theorem heat_symbol_norm_bounds {d : ℕ} (h t : ℝ) (ht : 0 ≤ t) (y : Frequency d) :
    Real.exp (-4 * (d : ℝ) * t / h^2) ≤ ‖heatSymbol h t y‖ ∧ ‖heatSymbol h t y‖ ≤ 1 := by
  rw [heatSymbol, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  constructor
  · apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_left (omega_upper h y) ht
    have E : 4 * (d : ℝ) * t / h^2 = t * (4 * (d : ℝ) / h^2) := by ring
    calc
      -4 * (d : ℝ) * t / h^2 = -(t * (4 * (d : ℝ) / h^2)) := by ring
      _ ≤ -t * omega h y := by linarith
  · rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (omega_nonnegative h y))

theorem heat_symbol_even {d : ℕ} (h t : ℝ) (y : Frequency d) :
    heatSymbol h t (-y) = heatSymbol h t y := by simp [heatSymbol, omega_even]

theorem wave_cos_symbol_bound {d : ℕ} (h c t : ℝ) (y : Frequency d) :
    ‖waveCosSymbol h c t y‖ ≤ 1 := by
  rw [waveCosSymbol, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

theorem wave_sin_symbol_bound {d : ℕ} (h c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t)
    (y : Frequency d) : ‖waveSinSymbol h c t y‖ ≤ t := by
  unfold waveSinSymbol
  split_ifs with hzero
  · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  · have ho : 0 < omega h y := lt_of_le_of_ne (omega_nonnegative h y) (Ne.symm hzero)
    have H : 0 < c * Real.sqrt (omega h y) := mul_pos hc (Real.sqrt_pos.2 ho)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos H, div_le_iff₀ H]
    calc
      _ ≤ |c*t*Real.sqrt (omega h y)| := Real.abs_sin_le_abs _
      _ = t * (c * Real.sqrt (omega h y)) := by
        rw [abs_of_nonneg (by positivity : 0 ≤ c*t*Real.sqrt (omega h y))]; ring

theorem wave_cos_symbol_even {d : ℕ} (h c t : ℝ) (y : Frequency d) :
    waveCosSymbol h c t (-y) = waveCosSymbol h c t y := by simp [waveCosSymbol, omega_even]

theorem wave_sin_symbol_even {d : ℕ} (h c t : ℝ) (y : Frequency d) :
    waveSinSymbol h c t (-y) = waveSinSymbol h c t y := by simp [waveSinSymbol, omega_even]

end Hartley
