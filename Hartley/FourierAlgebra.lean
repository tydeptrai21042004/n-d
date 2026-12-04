import Hartley.FiniteYoungRatio

open scoped BigOperators
namespace Hartley

/-- Basic phase additivity on the actual lattice. -/
theorem phase_add_lattice {d : ℕ} (h : ℝ) (m n : Lattice d) (y : Frequency d) :
    phase h (m+n) y = phase h m y + phase h n y := by
  simp [phase, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, mul_add]

theorem fourierKernel_add (x y : ℝ) :
    fourierKernel (x+y) = fourierKernel x * fourierKernel y := by
  unfold fourierKernel
  rw [show -((x+y : ℝ) : ℂ) * Complex.I =
    -(x : ℂ) * Complex.I + -(y : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_add _ _

/-- Uniform real Hartley kernel estimate; avoids interpolation. -/
theorem cas_sq_le_two (x : ℝ) : cas x ^ 2 ≤ 2 := by
  unfold cas
  have h := Real.sin_sq_add_cos_sq x
  have h' := sq_nonneg (Real.cos x - Real.sin x)
  nlinarith

/-- The fourth-power ratio at p=4/3 reduces to exact arithmetic once the
trigonometric moment identity is established. The polynomial bound is separate
from the analytic identity and does not assume the sharp norm theorem. -/
theorem fourth_moment_poly_nonneg (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ (3/2 : ℝ) + 2*s + 6*s^2 + (3/2)*s^4 := by positivity

/-- For any character, the finite convolution evaluation factors exactly.
This is the pair-sum identity used in the finite Fourier factorization. -/
theorem pair_character_factorization {X : Type*} [Add X]
    (s t : Finset X) (f g χ : X → ℂ)
    (hχ : ∀ x y, χ (x+y) = χ x * χ y) :
    (∑ x ∈ s, ∑ y ∈ t, f x * g y * χ (x+y)) =
      (∑ x ∈ s, f x * χ x) * (∑ y ∈ t, g y * χ y) := by
  classical
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [hχ]
  ring

/-- A concrete Fourier specialization with the manuscript's normalization. -/
theorem lattice_pair_fourier_factorization {d : ℕ} (h : ℝ)
    (s t : Finset (Lattice d)) (f g : Seq d) (y : Frequency d) :
    (h : ℂ)^(2*d) * (∑ x ∈ s, ∑ z ∈ t, f x * g z * fourierKernel (phase h (x+z) y)) =
      fourierPartial h s f y * fourierPartial h t g y := by
  rw [pair_character_factorization s t f g (fun x => fourierKernel (phase h x y))
    (fun x z => by
      change fourierKernel (phase h (x + z) y) =
        fourierKernel (phase h x y) * fourierKernel (phase h z y)
      rw [phase_add_lattice, fourierKernel_add])]
  unfold fourierPartial
  rw [two_mul, pow_add]
  ring

/-- Elementary finite-sum bridge for positive exponents. This bridges real
counting moments to infinite sums, not yet to eLpNorm. -/
theorem finiteMoment_eq_tsum_supported {X : Type*} (w p : ℝ) (hp : 0 < p)
    (s : Finset X) (f : X → ℂ) (hs : ∀ x ∉ s, f x = 0) :
    finiteMoment w p s f = w * ∑' x, Real.rpow ‖f x‖ p := by
  classical
  unfold finiteMoment
  congr 1
  symm
  apply tsum_eq_sum
  intro x hx
  simp [hs x hx, Real.zero_rpow (ne_of_gt hp)]

end Hartley
