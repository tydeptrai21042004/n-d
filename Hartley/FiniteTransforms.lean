import Hartley.FiniteNorms

open scoped BigOperators
namespace Hartley

/-- The phase identity for complex characters, using actual real trigonometry. -/
theorem cas_fourier_kernel (θ : ℝ) :
    (cas θ : ℂ) = a * fourierKernel θ + b * fourierKernel (-θ) := by
  apply Complex.ext <;>
    simp [cas, a, b, fourierKernel, Complex.exp_re, Complex.exp_im,
      Complex.mul_re, Complex.mul_im, Real.cos_neg, Real.sin_neg,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> (first | rfl | ring <;> rfl)

theorem phase_neg_frequency {d : ℕ} (h : ℝ) (n : Lattice d) (y : Frequency d) :
    phase h n (-y) = -phase h n y := by
  simp [phase, mul_neg, Finset.sum_neg_distrib]

theorem phase_neg_lattice {d : ℕ} (h : ℝ) (n : Lattice d) (y : Frequency d) :
    phase h (-n) y = -phase h n y := by
  simp [phase, neg_mul, Finset.sum_neg_distrib, mul_neg]

noncomputable def jointPartial {d : ℕ} (h : ℝ) (s : Finset (Lattice d))
    (f : Seq d) (y : Frequency d) : ℂ :=
  (h : ℂ)^d * ∑ n ∈ s, f n * (cas (phase h n y) : ℂ)

theorem joint_partial_conversion {d : ℕ} (h : ℝ) (s : Finset (Lattice d))
    (f : Seq d) (y : Frequency d) :
    jointPartial h s f y = a * fourierPartial h s f y + b * fourierPartial h s f (-y) := by
  unfold jointPartial fourierPartial
  simp only [phase_neg_frequency, cas_fourier_kernel]
  have H : (∑ n ∈ s, f n * (a * fourierKernel (phase h n y) + b * fourierKernel (-(phase h n y)))) =
      (∑ n ∈ s, (a * (f n * fourierKernel (phase h n y)) + b * (f n * fourierKernel (-(phase h n y))))) := by
    apply Finset.sum_congr rfl
    intro n hn
    ring
  rw [H, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum] <;> ring

/-- Bridge the finite-support formula to the original infinite series. -/
theorem joint_finsupp_partial {d : ℕ} (h : ℝ) (f : FinSeq d) (y : Frequency d) :
    jointHartley h f y = jointPartial h f.support f y := by
  classical
  unfold jointHartley jointPartial
  congr 1
  apply tsum_eq_sum
  intro n hn
  have hz : f n = 0 := by simpa [Finsupp.mem_support_iff] using hn
  simp [hz]

theorem fourier_finsupp_partial {d : ℕ} (h : ℝ) (f : FinSeq d) (y : Frequency d) :
    fourier h f y = fourierPartial h f.support f y := by
  classical
  unfold fourier fourierPartial
  congr 1
  apply tsum_eq_sum
  intro n hn
  have hz : f n = 0 := by simpa [Finsupp.mem_support_iff] using hn
  simp [hz]

theorem joint_finsupp_conversion {d : ℕ} (h : ℝ) (f : FinSeq d) (y : Frequency d) :
    jointHartley h f y = a * fourier h f y + b * fourier h f (-y) := by
  rw [joint_finsupp_partial h f y, fourier_finsupp_partial h f y,
    fourier_finsupp_partial h f (-y)]
  exact joint_partial_conversion h f.support f y

/-- The exact compressed Hartley polynomial along the manuscript curve. -/
theorem compressed_joint_polynomial {d : ℕ} (N : ℤ) (s : Finset (Lattice d))
    (f : Seq d) (t : ℝ) (he : Set.InjOn (encode N) (↑s : Set (Lattice d))) :
    (∑ k ∈ s.image (encode N), atomicPush s (encode N) f k * (cas ((k : ℝ)*t) : ℂ)) =
      jointPartial 1 s f (curve N t) := by
  classical
  rw [Finset.sum_image (fun x hx y hy h => he hx hy h)]
  simp only [jointPartial, Complex.ofReal_one, one_pow, one_mul, phase_curve]
  apply Finset.sum_congr rfl
  intro n hn
  rw [atomicPush_at_injective s (encode N) f he n hn]

end Hartley
