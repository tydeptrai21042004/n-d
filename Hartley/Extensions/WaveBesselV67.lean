import Hartley.Extensions.BesselPhysicalV66
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open MeasureTheory Set
open scoped ENNReal BigOperators
namespace Hartley

/-- Even Bessel order is also even in the real argument. -/
theorem besselJ_argument_even_v67_candidate (n : ℤ) (s : ℝ) :
    besselJEven n (-s) = besselJEven n s := by
  unfold besselJEven
  apply tsum_congr
  intro m
  have E : (-s)/2 = -(s/2) := by ring
  simp only [E,show 2*m+2*n.natAbs=2*(m+n.natAbs) by omega,pow_mul,neg_sq]

/-- The even-order J coefficient is the actual alternating exponential
Fourier coefficient, including negative lattice indices. -/
theorem besselJ_character_v67_candidate (x : ℝ) (k : ℤ) :
    inverseFourier 1 (exponentialCharacterSeriesV63 (x:ℂ) (-x:ℂ)) (fun _ => 2*k) =
      (besselJEven k (2*x):ℂ) := by
  have H (a : ℝ) (m : ℕ) :
      inverseFourier 1 (exponentialCharacterSeriesV63 (a:ℂ) (-a:ℂ)) (fun _ => 2*(m:ℤ)) =
        (besselJEven (m:ℤ) (2*a):ℂ) := by
    rw [← show ((2*m:ℕ):ℤ)=2*(m:ℤ) by push_cast; ring,
      exponential_diagonal_v66_candidate,besselJEven,Complex.ofReal_tsum]
    apply tsum_congr; intro j
    have E : 2*a/2=a := by ring
    rw [E,Int.natAbs_natCast,show 2*j+2*m=(j+2*m)+j by omega,pow_add]
    push_cast
    rw [neg_pow]
    ring
  by_cases hk : 0 ≤ k
  · have E : (k.natAbs:ℤ)=k := Int.natAbs_of_nonneg hk
    simpa only [E] using H x k.natAbs
  · have E : -(k.natAbs:ℤ)=k := by omega
    have C : ((2*k.natAbs:ℕ):ℤ)=2*(k.natAbs:ℤ) := by
      push_cast
      ring
    have E2 : 2*k=-((2*k.natAbs:ℕ):ℤ) := by
      calc
        2*k = 2*(-(k.natAbs:ℤ)) := congrArg (fun a : ℤ => 2*a) E.symm
        _ = -((2*k.natAbs:ℕ):ℤ) := by rw [C]; ring
    rw [E2,exponential_diagonal_negative_v66_candidate,C]
    have H' := H (-x) k.natAbs
    simp only [Complex.ofReal_neg,neg_neg] at H'
    rw [H',show 2*(-x)=-(2*x) by ring,besselJ_argument_even_v67_candidate]
    have J := besselJ_even_order_v58_candidate (k.natAbs:ℤ) (2*x)
    rw [E] at J
    exact congrArg Complex.ofReal J.symm

/-- Reduce a one-dimensional physical inverse transform to the normalized
circle integral. -/
theorem inverseFourier_circle_v67_candidate (g : ℝ → ℂ) (hg : Continuous g) (k : ℤ) :
    inverseFourier 1 (fun y : Frequency 1 => g (y 0)) (fun _ => k) =
      ∫ t, g t * fourierKernel (-(k:ℝ)*t) ∂circleInterval := by
  unfold inverseFourier
  let F : ℝ → ℂ := fun t => g t * fourierKernel (-(k:ℝ)*t)
  have hF : Continuous F := by unfold F fourierKernel; fun_prop
  have E : (fun y : Frequency 1 => g (y 0) * fourierKernel (-(phase 1 (fun _ => k) y))) =
      fun y => F (y 0) := by
    funext y; simp [F,phase,neg_mul]
  rw [E,← integral_map (measurable_pi_apply (0:Fin 1)).aemeasurable hF.aestronglyMeasurable,
    freqMeasure_eval (0:Fin 1)]

/-- The alternating exponential product has imaginary phase -2x sin θ
with the repository's negative-sign Fourier convention. -/
theorem alternating_exponential_v67_candidate (x t : ℝ) :
    exponentialCharacterSeriesV63 (x:ℂ) (-x:ℂ) (fun _ => t) =
      fourierKernel (2*x*Real.sin t) := by
  rw [exponential_character_product_v63_candidate,← Complex.exp_add]
  unfold fourierKernel
  congr 1
  apply Complex.ext <;> simp [Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,
    Real.cos_neg,Real.sin_neg,Complex.sin_ofReal_re]
  all_goals ring

/-- Circle coefficient of cos(2x sin θ) at even order. Both exponential
signs have the same coefficient, so their arithmetic mean does as well. -/
theorem besselJ_cosine_circle_v67_candidate (x : ℝ) (k : ℤ) :
    (∫ t, (Real.cos (2*x*Real.sin t):ℂ)*fourierKernel (-(2*(k:ℝ))*t) ∂circleInterval) =
      (besselJEven k (2*x):ℂ) := by
  let a : ℝ → ℂ := fun t => fourierKernel (2*x*Real.sin t)
  let b : ℝ → ℂ := fun t => fourierKernel (2*(-x)*Real.sin t)
  let w : ℝ → ℂ := fun t => fourierKernel (-(2*(k:ℝ))*t)
  have ha : Continuous a := by unfold a fourierKernel; fun_prop
  have hb : Continuous b := by unfold b fourierKernel; fun_prop
  have hw : Continuous w := by unfold w fourierKernel; fun_prop
  have A := besselJ_character_v67_candidate x k
  have B := besselJ_character_v67_candidate (-x) k
  have Ea : exponentialCharacterSeriesV63 (x:ℂ) (-x:ℂ) = fun y => a (y 0) := by
    funext y
    have E : (fun _ : Fin 1 => y 0) = y := by funext j; fin_cases j; rfl
    simpa only [a,E] using alternating_exponential_v67_candidate x (y 0)
  have Eb : exponentialCharacterSeriesV63 ((-x:ℝ):ℂ) (-((-x:ℝ):ℂ)) = fun y => b (y 0) := by
    funext y
    have E : (fun _ : Fin 1 => y 0) = y := by funext j; fin_cases j; rfl
    simpa only [b,E,Complex.ofReal_neg] using alternating_exponential_v67_candidate (-x) (y 0)
  rw [Ea,inverseFourier_circle_v67_candidate a ha] at A
  rw [Eb,inverseFourier_circle_v67_candidate b hb] at B
  have A' : (∫ t, a t*w t ∂circleInterval) = (besselJEven k (2*x):ℂ) := by
    simpa [w,Int.cast_mul] using A
  have B' : (∫ t, b t*w t ∂circleInterval) = (besselJEven k (2*x):ℂ) := by
    rw [show 2*(-x)=-(2*x) by ring,besselJ_argument_even_v67_candidate] at B
    simpa [w,Int.cast_mul] using B
  letI : IsFiniteMeasure circleInterval := ⟨by rw [circleInterval_mass]; exact ENNReal.one_lt_top⟩
  have ia : Integrable (fun t => a t*w t) circleInterval := by
    apply Integrable.of_bound (ha.mul hw).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall (fun t => by simp [a,w,fourierKernel_norm])
  have ib : Integrable (fun t => b t*w t) circleInterval := by
    apply Integrable.of_bound (hb.mul hw).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall (fun t => by simp [b,w,fourierKernel_norm])
  have E : (fun t => (Real.cos (2*x*Real.sin t):ℂ)*w t) =
      fun t => ((a t*w t)+(b t*w t))/2 := by
    funext t
    have H : a t+b t = 2*(Real.cos (2*x*Real.sin t):ℂ) := by
      have H0 (s : ℝ) : fourierKernel s + fourierKernel (-s) = (2*Real.cos s:ℝ) := by
        apply Complex.ext <;> simp [fourierKernel,Complex.exp_re,Complex.exp_im,Complex.mul_re,
          Complex.mul_im,Real.cos_neg,Real.sin_neg,Complex.cos_ofReal_re]
        all_goals ring
      change fourierKernel (2*x*Real.sin t) + fourierKernel (2*(-x)*Real.sin t) = _
      rw [show 2*(-x)*Real.sin t = -(2*x*Real.sin t) by ring, H0]
      push_cast
      ring
    rw [← add_mul,H]; ring
  change (∫ t, (Real.cos (2*x*Real.sin t):ℂ)*w t ∂circleInterval) = _
  rw [E,integral_div,integral_add ia ib,A',B']
  ring

/-- The half-angle substitution preserves the normalized circle mean for
functions of period π. No unproved replacement of half-period integrals. -/
theorem halfAngle_circle_v67_candidate (g : ℝ → ℂ) (hg : Continuous g)
    (hp : Function.Periodic g Real.pi) :
    (∫ t, g (t/2) ∂circleInterval) = ∫ t, g t ∂circleInterval := by
  simp only [circleInterval,integral_smul_measure]
  apply congrArg (fun z : ℂ => (ENNReal.ofReal ((2*Real.pi)⁻¹)).toReal • z)
  simp only [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  rw [intervalIntegral.integral_comp_div g (by norm_num : (2:ℝ) ≠ 0)]
  have H1 := hp.intervalIntegral_add_eq (-Real.pi/2) (-Real.pi)
  have H2 := hp.intervalIntegral_add_eq (-Real.pi/2) 0
  rw [show -Real.pi/2+Real.pi=Real.pi/2 by ring,neg_add_cancel] at H1
  rw [show -Real.pi/2+Real.pi=Real.pi/2 by ring,zero_add] at H2
  have hi1 : IntervalIntegrable g volume (-Real.pi) 0 := hg.intervalIntegrable _ _
  have hi2 : IntervalIntegrable g volume 0 Real.pi := hg.intervalIntegrable _ _
  have H3 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  rw [← H3,← H1,← H2,show (-Real.pi)/2= -Real.pi/2 by ring]
  rw [two_smul]

/-- Unit-box half-angle cosine coefficient; the integrand really is π-periodic
because the order is even. -/
theorem wave_halfAngle_coefficient_v67_candidate (x : ℝ) (k : ℤ) :
    inverseFourier 1 (fun y : Frequency 1 => (Real.cos (2*x*Real.sin (y 0/2)):ℂ)) (fun _ => k) =
      (besselJEven k (2*x):ℂ) := by
  rw [inverseFourier_circle_v67_candidate
    (fun t : ℝ => (Real.cos (2*x*Real.sin (t/2)):ℂ)) (by fun_prop) k]
  let g : ℝ → ℂ := fun t => (Real.cos (2*x*Real.sin t):ℂ)*fourierKernel (-(2*(k:ℝ))*t)
  have hg : Continuous g := by unfold g fourierKernel; fun_prop
  have hp : Function.Periodic g Real.pi := by
    intro t
    have E : -(2*(k:ℝ))*(t+Real.pi) = -(2*(k:ℝ))*t + ((-k:ℤ):ℝ)*(2*Real.pi) := by push_cast; ring
    unfold g
    rw [Real.sin_add_pi,show 2*x*(-Real.sin t)= -(2*x*Real.sin t) by ring,Real.cos_neg,E,fourierKernel_period_shift]
  have E : (fun t => (Real.cos (2*x*Real.sin (t/2)):ℂ)*fourierKernel (-(k:ℝ)*t)) =
      fun t => g (t/2) := by
    funext t
    unfold g
    rw [show -(2*(k:ℝ))*(t/2)=-(k:ℝ)*t by ring]
  rw [E,halfAngle_circle_v67_candidate g hg hp]
  exact besselJ_cosine_circle_v67_candidate x k

/-- Original physical wave Bessel target, for arbitrary real t and integer n. -/
theorem waveBesselIdentity_v67_candidate : Targets.WaveBesselIdentity := by
  intro h c t n hh hc
  let x : ℝ := c*t/h
  let G : Frequency 1 → ℂ := fun y => (Real.cos (2*x*Real.sin (y 0/2)):ℂ)
  have hg : Continuous G := by unfold G; fun_prop
  have E : waveCosSymbol (d:=1) h c t = G ∘ physicalDilation h := by
    funext y
    simp only [waveCosSymbol,G,Function.comp_apply,physicalDilation,omega,Fin.sum_univ_one]
    have H : Real.sqrt (4/h^2*Real.sin (h*y 0/2)^2) = 2/h*|Real.sin (h*y 0/2)| := by
      rw [show 4/h^2*Real.sin (h*y 0/2)^2=(2/h*Real.sin (h*y 0/2))^2 by ring,
        Real.sqrt_sq_eq_abs,abs_mul,abs_of_pos (div_pos (by norm_num) hh)]
    rw [H]
    congr 1
    by_cases hs : 0 ≤ Real.sin (h*y 0/2)
    · rw [abs_of_nonneg hs]; congr 1; unfold x; ring
    · rw [abs_of_neg (lt_of_not_ge hs),show c*t*(2/h * -Real.sin (h*y 0/2))= -(2*x*Real.sin (h*y 0/2)) by unfold x; ring,Real.cos_neg]
  have hn : n = fun _ => n 0 := by funext j; fin_cases j; rfl
  unfold waveCosKernel
  rw [E,inverseFourier_dilation_v66_candidate h hh G hg,hn]
  change (h^1)⁻¹ • inverseFourier 1 (fun y : Frequency 1 => (Real.cos (2*x*Real.sin (y 0/2)):ℂ)) (fun _ => n 0) = _
  rw [wave_halfAngle_coefficient_v67_candidate]
  simp only [pow_one,Complex.real_smul,← Complex.ofReal_mul]
  congr 1
  have H : 2*x=2*c*t/h := by unfold x; ring
  rw [H]

end Hartley
