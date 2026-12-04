import Hartley.FrequencyMarginal

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
namespace Hartley

/-- Ordinary (unnormalized) interval measure, used before product integration. -/
noncomputable def rawCircle : Measure ℝ := volume.restrict (Set.Icc (-Real.pi) Real.pi)

theorem rawCircle_integral_character (k : ℤ) :
    (∫ t, fourierKernel ((k : ℝ) * t) ∂rawCircle) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    have hmass : rawCircle Set.univ = ENNReal.ofReal (2*Real.pi) := by
      unfold rawCircle
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
      congr 1
      ring
    simp [fourierKernel, integral_const, Measure.real, hmass] <;>
      exact Real.pi_nonneg
  · rw [if_neg hk]
    let c : ℂ := -(k : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hk)) Complex.I_ne_zero
    have H : (fun t : ℝ => fourierKernel ((k : ℝ) * t)) = fun t : ℝ => Complex.exp (c * t) := by
      funext t
      unfold fourierKernel c
      push_cast
      congr 1
      ring
    have hends : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      have E := fourierKernel_period_shift ((k : ℝ) * (-Real.pi)) k
      have E' : (k : ℝ) * (-Real.pi) + (k : ℝ) * (2 * Real.pi) = (k : ℝ) * Real.pi := by ring
      rw [E'] at E
      exact (congrFun H Real.pi).symm.trans (E.trans (congrFun H (-Real.pi)))
    rw [H]
    change (∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp (c * t)) = 0
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_exp_mul_complex hc, hends, sub_self, zero_div]

theorem circle_integral_character (k : ℤ) :
    (∫ t, fourierKernel ((k : ℝ) * t) ∂circleInterval) = if k = 0 then 1 else 0 := by
  change (∫ t, fourierKernel ((k : ℝ) * t) ∂(ENNReal.ofReal ((2 * Real.pi)⁻¹) • rawCircle)) = _
  rw [integral_smul_measure, rawCircle_integral_character]
  split_ifs with hk
  · rw [ENNReal.toReal_ofReal (by positivity)]
    change (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = 1
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0), Complex.ofReal_one]
  · simp

theorem character_product {d : ℕ} (n : Lattice d) (y : Frequency d) :
    fourierKernel (phase 1 n y) = ∏ j, fourierKernel ((n j : ℝ) * y j) := by
  unfold phase
  rw [one_mul, fourierKernel_finset_sum]

/-- Exact orthogonality for the manuscript's actual frequency box at h=1. -/
theorem freq_character_integral {d : ℕ} (n : Lattice d) :
    (∫ y, fourierKernel (phase 1 n y) ∂freqMeasure d 1) = if n = 0 then 1 else 0 := by
  classical
  have Hbox : box d 1 = Set.univ.pi (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi) := by
    ext y; simp [box, Set.mem_Icc, Pi.le_def]
  have Hr : (volume : Measure (Frequency d)).restrict (box d 1) = Measure.pi (fun _ : Fin d => rawCircle) := by
    rw [Hbox]
    exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) _
  simp only [freqMeasure, Hr, integral_smul_measure]
  simp_rw [character_product]
  -- Instantiate the dependent product family before rewriting the integral.
  letI : SigmaFinite rawCircle := by
    unfold rawCircle
    infer_instance
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (ι := Fin d) (E := fun _ => ℝ) (μ := fun _ => rawCircle)
    (fun j t => fourierKernel ((n j : ℝ) * t))]
  simp_rw [rawCircle_integral_character]
  by_cases hn : n = 0
  · subst n
    simp only [Pi.zero_apply, if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.toReal_ofReal (by positivity)]
    change (((((2 * Real.pi)^d)⁻¹ : ℝ)) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)^d = 1
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity : (2 * Real.pi)^d ≠ 0), Complex.ofReal_one]
  · have hj : ∃ j : Fin d, n j ≠ 0 := by
      by_contra! H
      exact hn (funext H)
    obtain ⟨j,hj⟩ := hj
    have H : (∏ i : Fin d, if n i = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
    rw [H, smul_zero, if_neg hn]

/-- Every individual character has exactly the correct moment for all sufficiently
large integer bases, with respect to the real interval and box in the manuscript. -/
theorem curve_character_eventual {d : ℕ} (n : Lattice d) :
    ∃ B : ℕ, ∀ N ≥ B,
      (∫ t, fourierKernel (phase 1 n (curve (N : ℤ) t)) ∂circleInterval) =
        ∫ y, fourierKernel (phase 1 n y) ∂freqMeasure d 1 := by
  by_cases hn : n = 0
  · subst n
    refine ⟨0, fun N _ => ?_⟩
    simp_rw [phase_curve]
    rw [circle_integral_character, freq_character_integral]
    simp [encode]
  · obtain ⟨B,hB⟩ := eventually_nonzero_frequencies {n} (by simpa)
    refine ⟨B, fun N hN => ?_⟩
    simp_rw [phase_curve]
    rw [circle_integral_character, freq_character_integral, if_neg hn,
      if_neg (hB N hN n (Finset.mem_singleton_self n))]

/-- Finite character-polynomial moments, not merely equality of individual samples.
The integrals are already evaluated on the physical measures. -/
theorem finite_character_moments_eventual {d : ℕ} (s : Finset (Lattice d)) (c : Lattice d → ℂ) :
    ∃ B : ℕ, ∀ N ≥ B,
      (∑ n ∈ s, c n * (∫ t, fourierKernel (phase 1 n (curve (N : ℤ) t)) ∂circleInterval)) =
        ∑ n ∈ s, c n * (∫ y, fourierKernel (phase 1 n y) ∂freqMeasure d 1) := by
  exact polynomial_moment_transfer s c _ _ (fun n _ => curve_character_eventual n)

end Hartley
