import Hartley.Extensions.FourierCoefficientV63
import Hartley.Extensions.AllExponentEvolutionV64
import Hartley.TensorWitness

open MeasureTheory Filter Set
open scoped ENNReal BigOperators
namespace Hartley

/-- Convert the unrestricted collision-filtered sum into the actual positive
integer diagonal, then reindex by the free natural number. -/
theorem exponential_diagonal_v66_candidate (z w : ℂ) (k : ℕ) :
    inverseFourier 1 (exponentialCharacterSeriesV63 z w) (fun _ => (k:ℤ)) =
      ∑' m : ℕ, (z^(m+k)/(Nat.factorial (m+k):ℂ))*(w^m/(Nat.factorial m:ℂ)) := by
  rw [exponential_character_integral_v63_candidate]
  let F : ℕ × ℕ → ℂ := fun p => (z^p.1/(Nat.factorial p.1:ℂ))*(w^p.2/(Nat.factorial p.2:ℂ))
  calc
    _ = ∑' p : {p : ℕ × ℕ // p.1=p.2+k}, F p.val := by
      let S : Set (ℕ × ℕ) := {p | p.1 = p.2+k}
      calc
        _ = ∑' p : ℕ × ℕ, S.indicator F p := by
          apply tsum_congr
          intro p
          have E : (p.1:ℤ)-(p.2:ℤ)=(k:ℤ) ↔ p ∈ S := by
            change (p.1:ℤ)-(p.2:ℤ)=(k:ℤ) ↔ p.1=p.2+k
            omega
          change (if (p.1:ℤ)-(p.2:ℤ)=(k:ℤ) then F p else 0) = S.indicator F p
          by_cases hp : p ∈ S
          · rw [if_pos (E.mpr hp), Set.indicator_of_mem hp]
          · rw [if_neg (fun H => hp (E.mp H)), Set.indicator_of_notMem hp]
        _ = _ := (tsum_subtype S F).symm
    _ = _ := ((besselDiagonalV58 k).tsum_eq (fun p => F p.val)).symm

/-- Negative integer Fourier order swaps the two exponential arguments. -/
theorem exponential_diagonal_negative_v66_candidate (z w : ℂ) (k : ℕ) :
    inverseFourier 1 (exponentialCharacterSeriesV63 z w) (fun _ => -(k:ℤ)) =
      inverseFourier 1 (exponentialCharacterSeriesV63 w z) (fun _ => (k:ℤ)) := by
  rw [exponential_character_integral_v63_candidate,exponential_character_integral_v63_candidate]
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  apply tsum_congr; intro p
  have E : (p.2:ℤ)-(p.1:ℤ)=-(k:ℤ) ↔ (p.1:ℤ)-(p.2:ℤ)=(k:ℤ) := by omega
  simp [E,mul_comm]

/-- The entire even-order J diagonal and the I diagonal both follow from the
same unrestricted exponential integral, at the unit normalization. -/
theorem besselI_character_v66_candidate (x : ℝ) (k : ℤ) :
    inverseFourier 1 (exponentialCharacterSeriesV63 (x:ℂ) (x:ℂ)) (fun _ => k) =
      (besselI k (2*x):ℂ) := by
  have H (m : ℕ) : inverseFourier 1 (exponentialCharacterSeriesV63 (x:ℂ) (x:ℂ)) (fun _ => (m:ℤ)) =
      (besselI (m:ℤ) (2*x):ℂ) := by
    rw [exponential_diagonal_v66_candidate,besselI,Complex.ofReal_tsum]
    apply tsum_congr; intro j
    have E : 2*x/2=x := by ring
    rw [E,Int.natAbs_natCast,show 2*j+m=(j+m)+j by omega,pow_add]
    push_cast; ring
  by_cases hk : 0 ≤ k
  · have E : (k.natAbs:ℤ)=k := Int.natAbs_of_nonneg hk
    simpa only [E] using H k.natAbs
  · have E : -(k.natAbs:ℤ)=k := by omega
    rw [← E,exponential_diagonal_negative_v66_candidate,besselI_even_candidate,H]

/-- Identify the exponential character series with its actual cosine exponential. -/
theorem besselI_cosine_v66_candidate (x : ℝ) (k : ℤ) :
    inverseFourier 1 (fun y : Frequency 1 => (Real.exp (2*x*Real.cos (y 0)):ℂ)) (fun _ => k) =
      (besselI k (2*x):ℂ) := by
  rw [← besselI_character_v66_candidate x k]
  congr 1
  funext y
  rw [exponential_character_product_v63_candidate,← Complex.exp_add,Complex.ofReal_exp]
  congr 1
  have E : fourierKernel (y 0)+fourierKernel (-y 0) = (2*Real.cos (y 0):ℝ) := by
    apply Complex.ext <;> simp [fourierKernel,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,
      Real.cos_neg,Real.sin_neg,Complex.cos_ofReal_re]; ring
  rw [← mul_add,E]
  push_cast; ring

/-- Inverse Fourier coefficients respect the manuscript's physical measure
normalization, including the factor h^{-d}. -/
theorem inverseFourier_dilation_v66_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (G : Frequency d → ℂ) (hG : Continuous G) (n : Lattice d) :
    inverseFourier h (G ∘ physicalDilation h) n = ((h^d)⁻¹:ℝ) • inverseFourier 1 G n := by
  unfold inverseFourier
  simp_rw [Function.comp_apply,phase_physical_scale h]
  exact integral_physical_dilation h hh (fun y => G y * fourierKernel (-(phase 1 n y)))
    (by unfold fourierKernel phase; fun_prop)

/-- Product integration for coordinate-dependent complex factors, not only
identical real functions. -/
theorem freq_complex_product_v66_candidate {d : ℕ} (g : Fin d → ℝ → ℂ)
    (_hg : ∀ j, Continuous (g j)) :
    (∫ y : Frequency d, ∏ j, g j (y j) ∂freqMeasure d 1) =
      ∏ j, ∫ t, g j t ∂circleInterval := by
  classical
  have Hbox : box d 1 = Set.univ.pi (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi) := by
    ext y; simp [box,Set.mem_Icc, Pi.le_def]
  have Hr : (volume : Measure (Frequency d)).restrict (box d 1) =
      Measure.pi (fun _ : Fin d => rawCircle) := by
    rw [Hbox]
    exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) _
  simp only [freqMeasure,Hr,circleInterval,integral_smul_measure]
  -- Instantiate the dependent product family before rewriting the integral.
  letI : SigmaFinite rawCircle := by
    unfold rawCircle
    infer_instance
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (ι := Fin d) (E := fun _ => ℝ) (μ := fun _ => rawCircle)
    (fun j t => g j t)]
  simp only [ENNReal.toReal_ofReal (by positivity : 0 ≤ ((2*Real.pi)^d)⁻¹),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*Real.pi)⁻¹),Complex.real_smul]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  let J : ℂ := ∏ j : Fin d, ∫ t, g j t ∂rawCircle
  change ((((2*Real.pi)^d)⁻¹:ℝ):ℂ) * J =
    (((2*Real.pi)⁻¹:ℝ):ℂ)^d * J
  have Hnorm : ((2*Real.pi)^d)⁻¹ = ((2*Real.pi)⁻¹)^d := by
    rw [inv_pow]
  rw [Hnorm, Complex.ofReal_pow]

/-- One normalized circle coefficient, including the exp(-s) factor. -/
theorem heat_circle_coefficient_v66_candidate (x : ℝ) (k : ℤ) :
    (∫ t, ((Real.exp (-2*x) * Real.exp (2*x*Real.cos t):ℝ):ℂ) *
        fourierKernel (-(k:ℝ)*t) ∂circleInterval) = (Real.exp (-2*x)*besselI k (2*x):ℝ) := by
  let g : ℝ → ℂ := fun t => (Real.exp (2*x*Real.cos t):ℂ)*fourierKernel (-(k:ℝ)*t)
  have hg : Continuous g := by unfold g fourierKernel; fun_prop
  have H := besselI_cosine_v66_candidate x k
  unfold inverseFourier at H
  have E : (fun y : Frequency 1 => (Real.exp (2*x*Real.cos (y 0)):ℂ)*
      fourierKernel (-(phase 1 (fun _ => k) y))) = fun y => g (y 0) := by
    funext y; simp [g,phase]
  rw [E,← integral_map (measurable_pi_apply (0:Fin 1)).aemeasurable hg.aestronglyMeasurable,
    freqMeasure_eval (0:Fin 1)] at H
  have E' : (fun t => ((Real.exp (-2*x)*Real.exp (2*x*Real.cos t):ℝ):ℂ)*fourierKernel (-(k:ℝ)*t)) =
      fun t => (Real.exp (-2*x):ℂ)*g t := by funext t; simp [g,mul_assoc]
  rw [E',integral_const_mul,H]
  push_cast; rfl

/-- Full multidimensional modified Bessel identity, using the physical
frequency dilation and product integration, not a formal power series
without a Fourier bridge. -/
theorem heatBesselIdentity_v66_candidate : Targets.HeatBesselIdentity := by
  intro d h t hd hh ht
  let x : ℝ := t/h^2
  let G : Frequency d → ℂ := fun y => ∏ j, ((Real.exp (-2*x)*Real.exp (2*x*Real.cos (y j)):ℝ):ℂ)
  have hg : Continuous G := by unfold G; fun_prop
  have he : heatSymbol (d:=d) h t = G ∘ physicalDilation h := by
    funext y
    simp only [heatSymbol,G,Function.comp_apply,physicalDilation]
    rw [← Complex.ofReal_prod]
    congr 1
    simp_rw [← Real.exp_add,← Real.exp_sum]
    congr 1
    unfold omega x
    rw [← mul_assoc,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j hj
    have H := Real.cos_two_mul (h*y j/2)
    rw [show 2*(h*y j/2)=h*y j by ring] at H
    have E : Real.cos (h*y j)=1-2*Real.sin (h*y j/2)^2 := by nlinarith [Real.sin_sq_add_cos_sq (h*y j/2)]
    rw [E]; ring
  funext n
  rw [heatKernel,if_neg ht.ne',he,inverseFourier_dilation_v66_candidate h hh G hg]
  unfold inverseFourier
  let g : Fin d → ℝ → ℂ := fun j z => ((Real.exp (-2*x)*Real.exp (2*x*Real.cos z):ℝ):ℂ)*
    fourierKernel (-(n j:ℝ)*z)
  have E : (fun y : Frequency d => G y * fourierKernel (-(phase 1 n y))) =
      fun y => ∏ j, g j (y j) := by
    funext y
    unfold G g phase
    rw [Finset.prod_mul_distrib,← fourierKernel_finset_sum]
    simp only [one_mul,neg_mul,Finset.sum_neg_distrib]
  rw [E,freq_complex_product_v66_candidate g (by intro j; unfold g fourierKernel; fun_prop)]
  simp_rw [g,heat_circle_coefficient_v66_candidate]
  unfold heatBessel
  rw [← Complex.ofReal_prod,Complex.real_smul,← Complex.ofReal_mul]
  have X : 2*x=2*t/h^2 := by unfold x; ring
  have Xn : -2*x= -(2*t/h^2) := by unfold x; ring
  rw [Xn,X]

end Hartley
