import Hartley.Extensions.BesselPositive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open scoped BigOperators
namespace Hartley

/-! Exact coefficient reindexing behind the heat I and even wave J Bessel
identities. The remaining bridge is termwise integration of the exponential
product on the physical torus. -/

/-- Pairs of nonnegative powers with difference k≥0 are exactly (m+k,m). -/
def besselDiagonalV58 (k : ℕ) : ℕ ≃ {p : ℕ × ℕ // p.1 = p.2+k} where
  toFun m := ⟨(m+k,m),rfl⟩
  invFun p := p.val.2
  left_inv m := rfl
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext p.property.symm rfl

/-- Reindex an arbitrary coefficient sum on a diagonal, without truncation. -/
theorem bessel_diagonal_tsum_v58_candidate (k : ℕ) (F : ℕ × ℕ → ℝ) :
    (∑' p : {p : ℕ × ℕ // p.1 = p.2+k}, F p.val) = ∑' m : ℕ, F (m+k,m) := by
  exact ((besselDiagonalV58 k).tsum_eq (fun p => F p.val)).symm

/-- The exact diagonal coefficient of a product of exponential series is
I_k(2x). This is a coefficient identity, not a numerical approximation. -/
theorem besselI_diagonal_v58_candidate (k : ℕ) (x : ℝ) :
    (∑' p : {p : ℕ × ℕ // p.1 = p.2+k},
      x^p.val.1/(Nat.factorial p.val.1:ℝ) * (x^p.val.2/(Nat.factorial p.val.2:ℝ))) =
      besselI (k:ℤ) (2*x) := by
  let F : ℕ × ℕ → ℝ := fun p =>
    x^p.1/(Nat.factorial p.1:ℝ) * (x^p.2/(Nat.factorial p.2:ℝ))
  change (∑' p : {p : ℕ × ℕ // p.1 = p.2+k}, F p.val) = _
  rw [bessel_diagonal_tsum_v58_candidate k F]
  try dsimp only [F]
  unfold besselI
  apply tsum_congr
  intro m
  have H : (2*x)/2=x := by ring
  rw [H]
  simp only [Int.natAbs_ofNat]
  rw [show 2*m+k=(m+k)+m by omega,pow_add x (m+k) m,div_mul_div_comm]
  congr 1 <;> ring

/-- The even-order J coefficient of the alternating exponential product. -/
theorem besselJ_diagonal_v58_candidate (k : ℕ) (x : ℝ) :
    (∑' p : {p : ℕ × ℕ // p.1 = p.2+2*k},
      x^p.val.1/(Nat.factorial p.val.1:ℝ) * ((-x)^p.val.2/(Nat.factorial p.val.2:ℝ))) =
      besselJEven (k:ℤ) (2*x) := by
  let F : ℕ × ℕ → ℝ := fun p =>
    x^p.1/(Nat.factorial p.1:ℝ) * ((-x)^p.2/(Nat.factorial p.2:ℝ))
  change (∑' p : {p : ℕ × ℕ // p.1 = p.2+2*k}, F p.val) = _
  rw [bessel_diagonal_tsum_v58_candidate (2*k) F]
  try dsimp only [F]
  unfold besselJEven
  apply tsum_congr
  intro m
  have H : (2*x)/2=x := by ring
  rw [H,neg_pow]
  simp only [Int.natAbs_ofNat]
  rw [show 2*m+2*k=(m+2*k)+m by omega,pow_add x (m+2*k) m,div_mul_div_comm]
  congr 1 <;> ring

/-- Absolute convergence of the actual even J series at all real arguments. -/
theorem besselJ_abs_summable_v58_candidate (n : ℤ) (s : ℝ) :
    Summable (fun m : ℕ => |(-1:ℝ)^m*(s/2)^(2*m+2*n.natAbs)/
      ((Nat.factorial m:ℝ)*(Nat.factorial (m+2*n.natAbs):ℝ))|) := by
  by_cases hs : s=0
  · subst s
    apply summable_of_ne_finset_zero (s:={0})
    intro m hm
    have hm0 : m ≠ 0 := by simpa using hm
    have hp : 2*m+2*n.natAbs ≠ 0 := by omega
    simp [zero_pow hp]
  · have H := besselI_summable_positive_candidate (2*(n.natAbs:ℤ)) |s| (abs_pos.mpr hs)
    have E : (2*(n.natAbs:ℤ)).natAbs = 2*n.natAbs := by
      rw [Int.natAbs_mul] <;> rfl
    rw [E] at H
    convert H using 1
    funext m
    simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 2),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ Nat.factorial m),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ Nat.factorial (m+2*n.natAbs))]

theorem besselJ_even_order_v58_candidate (n : ℤ) (s : ℝ) :
    besselJEven (-n) s = besselJEven n s := by simp [besselJEven,Int.natAbs_neg]

end Hartley
