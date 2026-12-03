import Hartley.Applications
import Mathlib.Analysis.SpecialFunctions.Exp

open scoped BigOperators
namespace Hartley

/-- Absolute convergence of the manuscript's I-series for positive argument.
The factorial (m+|k|)! is at least one, and the resulting majorant is an
ordinary exponential series. -/
theorem besselI_summable_positive_candidate (k : ℤ) (s : ℝ) (hs : 0 < s) :
    Summable (fun m : ℕ => (s/2)^(2*m+k.natAbs) /
      ((Nat.factorial m : ℝ)*(Nat.factorial (m+k.natAbs) : ℝ))) := by
  let x : ℝ := s/2
  have hx : 0 < x := by dsimp [x]; positivity
  have H : Summable (fun m : ℕ => (x^2)^m / (Nat.factorial m : ℝ)) := by
    first | exact Real.summable_pow_div_factorial _ | exact?
  apply (H.mul_left (x^k.natAbs)).of_nonneg_of_le
  · intro m; positivity
  · intro m
    change x^(2*m+k.natAbs) / ((Nat.factorial m : ℝ)*(Nat.factorial (m+k.natAbs) : ℝ)) ≤
      x^k.natAbs * ((x^2)^m / (Nat.factorial m : ℝ))
    have hfac : (1 : ℝ) ≤ (Nat.factorial (m+k.natAbs) : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (Nat.factorial_pos (m+k.natAbs)))
    have hden : 0 < (Nat.factorial m : ℝ) := by positivity
    rw [pow_add,pow_mul]
    rw [div_le_iff₀ (by positivity)]
    calc
      _ = x^k.natAbs * (x^2)^m := by ring
      _ ≤ x^k.natAbs * (x^2)^m * (Nat.factorial (m+k.natAbs) : ℝ) := by
        exact le_mul_of_one_le_right (by positivity) hfac
      _ = _ := by field_simp [hden.ne'] <;> ring

/-- The first strictly positive summand gives positivity of I_k(s). -/
theorem besselI_pos_candidate (k : ℤ) (s : ℝ) (hs : 0 < s) : 0 < besselI k s := by
  let a : ℕ → ℝ := fun m => (s/2)^(2*m+k.natAbs) /
      ((Nat.factorial m : ℝ)*(Nat.factorial (m+k.natAbs) : ℝ))
  have ha : Summable a := besselI_summable_positive_candidate k s hs
  have H : a 0 ≤ ∑' m, a m := by
    simpa using ha.sum_le_tsum ({0} : Finset ℕ) (fun m _ => by dsimp [a]; positivity)
  have hp : 0 < a 0 := by dsimp [a]; positivity
  exact hp.trans_le H

/-- Evenness in the integer Bessel order follows from the actual series. -/
theorem besselI_even_candidate (k : ℤ) (s : ℝ) : besselI (-k) s = besselI k s := by
  simp [besselI,Int.natAbs_neg]

theorem heatBessel_positive_candidate {d : ℕ} (h t : ℝ) (hh : 0 < h) (ht : 0 < t)
    (n : Lattice d) : 0 < (heatBessel h t n).re := by
  unfold heatBessel
  rw [Complex.ofReal_re]
  apply mul_pos (by positivity)
  apply Finset.prod_pos
  intro j hj
  exact mul_pos (Real.exp_pos _) (besselI_pos_candidate _ _ (by positivity))

theorem heatBessel_even_candidate {d : ℕ} (h t : ℝ) (n : Lattice d) :
    heatBessel h t (-n) = heatBessel h t n := by
  simp [heatBessel,Pi.neg_apply,besselI_even_candidate]

end Hartley
