import Hartley.CharacterMoments

open MeasureTheory
open scoped BigOperators ENNReal
namespace Hartley

theorem freqMeasure_mass_one (d : ℕ) : freqMeasure d 1 Set.univ = 1 := by
  have hp : 0 < 2 * Real.pi := by positivity
  unfold freqMeasure box
  rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc_pi, smul_eq_mul]
  simp only [div_one]
  have H : Real.pi - -Real.pi = 2 * Real.pi := by ring
  simp only [H, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow hp.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hp.le _)),
    inv_mul_cancel₀ (pow_ne_zero _ hp.ne'), ENNReal.ofReal_one]

theorem freq_character_integrable {d : ℕ} (n : Lattice d) :
    Integrable (fun y => fourierKernel (phase 1 n y)) (freqMeasure d 1) := by
  letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  apply Integrable.of_bound ((fourierKernel_continuous.comp (phase_continuous 1 n)).aestronglyMeasurable) 1
  exact Filter.Eventually.of_forall (fun y => le_of_eq (fourierKernel_norm _))

/-- Fourier inversion on the actual infinite-lattice finite-support subspace,
not on a cyclic grid. The L² completion step remains separate. -/
theorem inverseFourier_finsupp_one {d : ℕ} (f : FinSeq d) :
    inverseFourier 1 (fourier 1 f) = (f : Seq d) := by
  classical
  funext n
  unfold inverseFourier
  simp_rw [fourier_finsupp_partial, fourierPartial, Complex.ofReal_one, one_pow, one_mul,
    Finset.sum_mul, mul_assoc, ← fourierKernel_add, ← phase_neg_lattice, ← phase_add_lattice]
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul, freq_character_integral]
    have H : ∀ m : Lattice d, m + -n = 0 ↔ m = n := by
      intro m; rw [← sub_eq_add_neg, sub_eq_zero]
    simp_rw [H]
    by_cases hn : n ∈ f.support
    · rw [Finset.sum_eq_single n]
      · simp
      · intro m hm hne; simp [hne]
      · exact fun h => (h hn).elim
    · have hf : f n = 0 := by simpa [Finsupp.mem_support_iff] using hn
      rw [hf]
      apply Finset.sum_eq_zero
      intro m hm
      have hne : m ≠ n := by intro E; subst m; exact hn hm
      simp [hne]
  · intro m hm
    exact (freq_character_integrable (m + -n)).const_mul (f m)

/-- Character orthogonality in the precise sign convention used for Fourier
analysis and synthesis. -/
theorem freq_character_pair_one {d : ℕ} (m n : Lattice d) :
    (∫ y, fourierKernel (phase 1 m y) * fourierKernel (-(phase 1 n y)) ∂freqMeasure d 1) =
      if m = n then 1 else 0 := by
  simp_rw [← fourierKernel_add, ← phase_neg_lattice, ← phase_add_lattice, freq_character_integral,
    ← sub_eq_add_neg, sub_eq_zero]

/-- The real Hartley kernel has exactly the same diagonal Gram integral. -/
theorem hartley_character_pair_one {d : ℕ} (m n : Lattice d) :
    (∫ y, (cas (phase 1 m y) : ℂ) * (cas (phase 1 n y) : ℂ) ∂freqMeasure d 1) =
      if m = n then 1 else 0 := by
  classical
  let χ : Lattice d → Frequency d → ℂ := fun k y => fourierKernel (phase 1 k y)
  have hχ : ∀ k, Integrable (χ k) (freqMeasure d 1) := freq_character_integrable
  have E : (fun y => (cas (phase 1 m y) : ℂ) * (cas (phase 1 n y) : ℂ)) =
      fun y => (a*a) * χ (m+n) y + (a*b) * χ (m + -n) y +
        (b*a) * χ (-m+n) y + (b*b) * χ (-m + -n) y := by
    funext y
    simp only [χ, cas_fourier_kernel, phase_add_lattice, phase_neg_lattice, fourierKernel_add]
    ring
  -- Explicit functions avoid higher-order metavariables in integral_add.
  have hA : Integrable (fun y => (a*a) * χ (m+n) y) (freqMeasure d 1) :=
    (hχ (m+n)).const_mul (a*a)
  have hB : Integrable (fun y => (a*b) * χ (m + -n) y) (freqMeasure d 1) :=
    (hχ (m + -n)).const_mul (a*b)
  have hC : Integrable (fun y => (b*a) * χ (-m+n) y) (freqMeasure d 1) :=
    (hχ (-m+n)).const_mul (b*a)
  have hD : Integrable (fun y => (b*b) * χ (-m + -n) y) (freqMeasure d 1) :=
    (hχ (-m + -n)).const_mul (b*b)
  have hAB : Integrable (fun y => (a*a) * χ (m+n) y + (a*b) * χ (m + -n) y)
      (freqMeasure d 1) := hA.add hB
  have hABC : Integrable (fun y => (a*a) * χ (m+n) y + (a*b) * χ (m + -n) y +
      (b*a) * χ (-m+n) y) (freqMeasure d 1) := hAB.add hC
  have Hsplit :
      (∫ y, (a*a) * χ (m+n) y + (a*b) * χ (m + -n) y +
        (b*a) * χ (-m+n) y + (b*b) * χ (-m + -n) y ∂freqMeasure d 1) =
      (∫ y, (a*a) * χ (m+n) y ∂freqMeasure d 1) +
      (∫ y, (a*b) * χ (m + -n) y ∂freqMeasure d 1) +
      (∫ y, (b*a) * χ (-m+n) y ∂freqMeasure d 1) +
      (∫ y, (b*b) * χ (-m + -n) y ∂freqMeasure d 1) := by
    rw [integral_add hABC hD, integral_add hAB hC, integral_add hA hB]
  rw [E, Hsplit]
  simp only [χ, integral_const_mul, freq_character_integral]
  have h₁ : -m + -n = 0 ↔ m+n = 0 := by rw [← neg_add, neg_eq_zero]
  have h₂ : m + -n = 0 ↔ m = n := by rw [← sub_eq_add_neg, sub_eq_zero]
  have h₃ : -m + n = 0 ↔ m = n := by rw [add_comm, ← sub_eq_add_neg, sub_eq_zero, eq_comm]
  -- Decide the original conditions directly. Rewriting an iff with `rw`
  -- under an ite can invalidate its dependent Decidable argument.
  have hab : a*b = (1/2 : ℂ) := coeff_prod
  have hba : b*a = (1/2 : ℂ) := by rw [mul_comm, coeff_prod]
  by_cases he : m = n
  · have hmn : m + -n = 0 := h₂.mpr he
    have hnm : -m + n = 0 := h₃.mpr he
    by_cases hs : m+n = 0
    · have hneg : -m + -n = 0 := h₁.mpr hs
      simp only [if_pos he, if_pos hs, if_pos hmn, if_pos hnm, if_pos hneg,
        mul_one, hab, hba]
      linear_combination coeff_sq_sum
    · have hneg : -m + -n ≠ 0 := fun h => hs (h₁.mp h)
      simp only [if_pos he, if_neg hs, if_pos hmn, if_pos hnm, if_neg hneg,
        mul_zero, mul_one, add_zero, zero_add, hab, hba]
      norm_num
  · have hmn : m + -n ≠ 0 := fun h => he (h₂.mp h)
    have hnm : -m + n ≠ 0 := fun h => he (h₃.mp h)
    by_cases hs : m+n = 0
    · have hneg : -m + -n = 0 := h₁.mpr hs
      simpa only [if_neg he, if_pos hs, if_neg hmn, if_neg hnm, if_pos hneg,
        mul_zero, mul_one, add_zero, zero_add] using coeff_sq_sum
    · have hneg : -m + -n ≠ 0 := fun h => hs (h₁.mp h)
      simp only [if_neg he, if_neg hs, if_neg hmn, if_neg hnm, if_neg hneg,
        mul_zero, add_zero]

/-- Integrated finite character polynomials, using the exact real-box moments. -/
theorem finite_character_integrals_eventual {d : ℕ} (s : Finset (Lattice d)) (c : Lattice d → ℂ) :
    ∃ B : ℕ, ∀ N ≥ B,
      (∫ t, ∑ n ∈ s, c n * fourierKernel (phase 1 n (curve (N : ℤ) t)) ∂circleInterval) =
      ∫ y, ∑ n ∈ s, c n * fourierKernel (phase 1 n y) ∂freqMeasure d 1 := by
  letI : IsFiniteMeasure circleInterval := ⟨by rw [circleInterval_mass]; exact ENNReal.one_lt_top⟩
  obtain ⟨B,hB⟩ := finite_character_moments_eventual s c
  refine ⟨B, fun N hN => ?_⟩
  have hi (n : Lattice d) : Integrable (fun t => fourierKernel (phase 1 n (curve (N : ℤ) t))) circleInterval := by
    have H : Continuous (fun t => fourierKernel (phase 1 n (curve (N : ℤ) t))) := by
      have hc : Continuous (curve (d := d) (N : ℤ)) := by unfold curve; fun_prop
      exact fourierKernel_continuous.comp ((phase_continuous 1 n).comp hc)
    apply Integrable.of_bound H.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall (fun t => le_of_eq (fourierKernel_norm _))
  have Hcircle :
      (∫ t, ∑ n ∈ s, c n * fourierKernel (phase 1 n (curve (N : ℤ) t)) ∂circleInterval) =
      ∑ n ∈ s, ∫ t, c n * fourierKernel (phase 1 n (curve (N : ℤ) t)) ∂circleInterval := by
    exact integral_finset_sum (s := s)
      (f := fun n t => c n * fourierKernel (phase 1 n (curve (N : ℤ) t)))
      (fun n _ => (hi n).const_mul (c n))
  have Hbox :
      (∫ y, ∑ n ∈ s, c n * fourierKernel (phase 1 n y) ∂freqMeasure d 1) =
      ∑ n ∈ s, ∫ y, c n * fourierKernel (phase 1 n y) ∂freqMeasure d 1 := by
    exact integral_finset_sum (s := s) (f := fun n y => c n * fourierKernel (phase 1 n y))
      (fun n _ => (freq_character_integrable n).const_mul (c n))
  rw [Hcircle, Hbox]
  simp_rw [integral_const_mul]
  exact hB N hN

end Hartley
