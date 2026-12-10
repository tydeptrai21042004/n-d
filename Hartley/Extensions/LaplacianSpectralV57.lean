import Hartley.Extensions.SpectralConjugacy
import Hartley.Extensions.LaplacianHilbert
import Hartley.Extensions.LaplacianRange

open MeasureTheory Filter Set
open scoped ENNReal BigOperators InnerProductSpace
namespace Hartley

/-- The generator kernel is even: prove it by the actual Fourier series. -/
theorem generator_even_v57_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) :
    reflect (latticeGenerator (d:=d) h) = latticeGenerator h := by
  have hm := latticeGenerator_mem_v50_candidate (d:=d) h hh
  apply fourier_absolute_injective_candidate h hh _ _ (seqMem_reflect h hh 1 one_ne_zero _ hm) hm
  funext y
  rw [fourier_reflect,latticeGenerator_symbol_v50_candidate h hh]
  change -(omega h (-y):ℂ) = -(omega h y:ℂ)
  rw [omega_even]

/-- Use the negative generator as the Hartley convolution kernel; it has
exactly the nonnegative real Laplacian symbol. -/
theorem negative_generator_symbol_v57_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) :
    jointHartley h (-latticeGenerator (d:=d) h) = fun y => (omega h y : ℂ) := by
  have hm := latticeGenerator_mem_v50_candidate (d:=d) h hh
  have he : reflect (-latticeGenerator (d:=d) h) = -latticeGenerator h := by
    funext n
    exact congrArg Neg.neg (congrFun (generator_even_v57_candidate (d:=d) h hh) n)
  rw [joint_operator_weighted_l1 h hh _ hm.neg, (phi_even_iff _).2 he]
  have E : -latticeGenerator (d:=d) h = (-1:ℂ) • latticeGenerator h := by
    funext n; simp
  rw [E]
  funext y
  rw [fourier_smul_v36_candidate,latticeGenerator_symbol_v50_candidate h hh]
  ring

theorem omega_complex_range_v57_candidate (d : ℕ) (h : ℝ) (hd : 0 < d) (hh : 0 < h) :
    (fun y => (omega (d:=d) h y : ℂ)) '' box d h = Complex.ofReal '' Icc 0 (4*(d:ℝ)/h^2) := by
  rw [← omega_range_candidate d h hd hh, Set.image_image]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The exact spectrum and norm of the actual negative lattice Laplacian,
including self-adjointness. Energy and operator exponential are not in this
statement and are not claimed by it. -/
theorem laplacian_spectral_core_v57_candidate (d : ℕ) (h : ℝ) (hd : 0 < d) (hh : 0 < h) :
    ∃ A : CoefficientL2 d →L[ℂ] CoefficientL2 d,
      (∀ x, unweightedCoefficients h (A x) = -laplacian h (unweightedCoefficients h x)) ∧
      ContinuousLinearMap.adjoint A = A ∧
      spectrum ℂ A = Complex.ofReal '' Icc 0 (4*(d:ℝ)/h^2) ∧
      ‖A‖ = 4*(d:ℝ)/h^2 := by
  let K : Seq d := -latticeGenerator h
  have hk : SeqMem h 1 K := (latticeGenerator_mem_v50_candidate h hh).neg
  have hs : jointHartley h K = fun y => (omega h y : ℂ) := negative_generator_symbol_v57_candidate h hh
  obtain ⟨A,hA,hU,_,hsp,hn,_⟩ := hartleySpectrumAll_v54_candidate d h hh K hk
  have he : reflect K = K := by
    funext n
    exact congrArg Neg.neg (congrFun (generator_even_v57_candidate (d:=d) h hh) n)
  have hcoeff (x : CoefficientL2 d) : unweightedCoefficients h (A x) = -laplacian h (unweightedCoefficients h x) := by
    rw [hA, (even_kernel_weighted h hh 2 (by norm_num) K _ hk (unweightedCoefficients_mem_candidate h hh x) he).1]
    have E : K = (-1:ℂ) • latticeGenerator h := by funext n; simp [K]
    rw [E,convF_smul_left_candidate,latticeGenerator_conv_v50_candidate h hh]
    funext n; simp
  have hself : ContinuousLinearMap.adjoint A = A := by
    let U := completePhysicalUnitary (d:=d) .joint h hh
    let M := 4*(d:ℝ)/h^2
    let B := physicalMultiplier53 h (fun y => (omega h y:ℂ))
      (Complex.continuous_ofReal.comp (omega_continuous_candidate h)).measurable M (by positivity)
      (fun y _ => by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (omega_nonnegative h y)]; exact omega_upper h y)
    have E : A = hilbertTransport54 h hh B := by
      apply ContinuousLinearMap.ext
      intro x
      apply U.injective
      rw [hilbertTransport54_apply]
      apply Lp.ext
      have H := hU x
      rw [hs] at H
      exact H.trans (physicalMultiplier53_ae h _ _ _ _ _ (U x)).symm
    rw [E,hilbertTransport54_adjoint]
    congr 1
    symm
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
    intro G J
    rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [physicalMultiplier53_ae h _ _ _ _ _ G,
      physicalMultiplier53_ae h _ _ _ _ _ J] with y hG hJ
    rw [hG,hJ]
    simp [RCLike.inner_apply,map_mul,mul_assoc,mul_comm,mul_left_comm]
  refine ⟨A,hcoeff,hself,?_,?_⟩
  · rw [hsp,hs,omega_complex_range_v57_candidate d h hd hh]
  · rw [hs] at hn
    have hm : freqNorm h ⊤ (fun y => (omega (d:=d) h y:ℂ)) = ENNReal.ofReal (4*(d:ℝ)/h^2) := by
      apply le_antisymm
      · rw [freqNorm,eLpNorm_exponent_top]
        apply eLpNormEssSup_le_of_ae_enorm_bound
        filter_upwards [physical_ae_box_v41_candidate d h] with y hy
        rw [← ofReal_norm_eq_enorm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (omega_nonnegative h y)]
        exact ENNReal.ofReal_le_ofReal (omega_upper h y)
      · let y : Frequency d := fun _ => Real.pi/h
        have hy : y ∈ box d h := by
          constructor
          · intro j
            change -Real.pi/h ≤ Real.pi/h
            rw [neg_div]
            exact neg_le_self (div_nonneg Real.pi_pos.le hh.le)
          · intro j; exact le_rfl
        have H := physical_top_ge_v53_candidate h hh (fun y => (omega (d:=d) h y:ℂ))
          (Complex.continuous_ofReal.comp (omega_continuous_candidate h)) y hy
        simpa [y,omega_corner_candidate h hh,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 4*(d:ℝ)/h^2)] using H
    rw [hm] at hn
    have H := congrArg ENNReal.toReal hn
    have hM : 0 ≤ 4*(d:ℝ)/h^2 := by positivity
    rw [ENNReal.toReal_ofReal (norm_nonneg A),ENNReal.toReal_ofReal hM] at H
    exact H

end Hartley
