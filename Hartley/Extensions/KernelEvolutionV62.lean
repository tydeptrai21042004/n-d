import Hartley.Extensions.EvolutionUniquenessV61
import Hartley.Extensions.PDEHilbertComplete

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-- Complex Fourier evaluation diagonalizes the concrete generator. -/
theorem generator_Fourier_eval_v62_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (y : Frequency d) (x : FourierL1Carrier d) :
    heatFourierEval h hh y (convolutionGeneratorV59 h hh x) =
      -(omega h y : ℂ) * heatFourierEval h hh y x := by
  change fourier h (physicalL1Sequence h (convolutionGeneratorV59 h hh x)) y = _
  rw [convolutionGenerator_sequence_v59_candidate]
  exact laplacianSymbol_v36_candidate d h _ hh (physicalL1Sequence_mem_candidate h hh x) y

/-- Scalar solution identity on the real time axis, using the complex
exponential to retain the full complex Fourier coefficient. -/
theorem scalar_exp_derivative_v62_candidate (a z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((s:ℂ)*a)*z)
      (a*(Complex.exp ((t:ℂ)*a)*z)) t := by
  have H : HasDerivAt (fun s : ℝ => (s:ℂ)*a) a t := by
    have H₀ : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
      simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
    simpa using H₀.mul_const a
  convert (H.cexp.mul_const z) using 1 <;> ring

/-- Identify the actual Fourier evaluation of the Banach-space exponential,
without assuming equality between the two heat kernels. -/
theorem orbit_Fourier_eval_v62_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (y : Frequency d) (x : FourierL1Carrier d) (t : ℝ) (ht : 0 ≤ t) :
    heatFourierEval h hh y
      (boundedOrbitV59 ((convolutionGeneratorV59 h hh).restrictScalars ℝ) x t) =
    heatSymbol h t y * heatFourierEval h hh y x := by
  let A := (convolutionGeneratorV59 (d:=d) h hh).restrictScalars ℝ
  let a : ℂ := -(omega h y : ℂ)
  let B : ℂ →L[ℝ] ℂ := (a • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  let L := (heatFourierEval h hh y).restrictScalars ℝ
  have hL (z : FourierL1Carrier d) : L (A z) = B (L z) :=
    generator_Fourier_eval_v62_candidate h hh y z
  have H := boundedOrbit_intertwine_v61_candidate A B L hL x t ht
  have S := boundedOrbit_unique_v61_candidate B (L x)
    (fun s => Complex.exp ((s:ℂ)*a)*L x) (by simp) (by
      intro s hs
      exact scalar_exp_derivative_v62_candidate a (L x) s) t ht
  change L (boundedOrbitV59 A x t) = heatSymbol h t y * L x
  rw [H,← S]
  change Complex.exp ((t:ℂ)*(-(omega h y:ℂ))) * L x = _
  rw [show (t:ℂ)*(-(omega h y:ℂ)) = ((-t*omega h y:ℝ):ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]
  rfl

/-- Actual heat kernel equals the bounded-operator exponential of the unit
on the complete physical l1 carrier. -/
theorem heatKernel_orbit_v62_candidate {d : ℕ} (h t : ℝ) (hh : 0 < h) (ht : 0 ≤ t) :
    physicalL1Sequence h (boundedOrbitV59
      ((convolutionGeneratorV59 (d:=d) h hh).restrictScalars ℝ)
      (physicalL1Unit h hh) t) = heatKernel h t := by
  obtain ⟨hm,hF⟩ := heatKernel_mem_symbol_v45_candidate (d:=d) h t hh ht
  apply fourier_absolute_injective_candidate h hh _ _ (physicalL1Sequence_mem_candidate h hh _) hm
  rw [hF]
  funext y
  change heatFourierEval h hh y _ = _
  rw [orbit_Fourier_eval_v62_candidate h hh y _ t ht]
  change heatSymbol h t y * fourier h (physicalL1Sequence h (physicalL1Unit h hh)) y = _
  rw [physicalL1Unit,physicalL1_left_candidate,fourier_delta_zero_candidate h hh]
  simp

/-- Identification of the actual heat solution for arbitrary l1 initial data. -/
theorem heatSolution_orbit_l1_v62_candidate {d : ℕ} (h κ t : ℝ) (hh : 0 < h)
    (hκ : 0 < κ) (ht : 0 ≤ t) (f : Seq d) (hf : SeqMem h 1 f) :
    physicalL1Sequence h (boundedOrbitV59
      ((convolutionGeneratorV59 h hh).restrictScalars ℝ)
      (physicalL1Coefficients h hh f hf) (κ*t)) = heatSolution h κ f t := by
  have hkt := mul_nonneg hκ.le ht
  obtain ⟨hk,hK⟩ := heatKernel_mem_symbol_v45_candidate (d:=d) h (κ*t) hh hkt
  unfold heatSolution
  apply fourier_absolute_injective_candidate h hh _ _ (physicalL1Sequence_mem_candidate h hh _)
    (convF_mem_one h hh _ _ hk hf)
  funext y
  change heatFourierEval h hh y _ = _
  rw [orbit_Fourier_eval_v62_candidate h hh y _ _ hkt,
    fourier_convolution_factorization h hh _ _ hk hf y,hK]
  change heatSymbol h (κ*t) y * fourier h (physicalL1Sequence h (physicalL1Coefficients h hh f hf)) y = _
  rw [physicalL1_left_candidate]

/-- A concrete differentiable extension of the l1 heat solution, and
pointwise uniqueness for this Banach-space evolution. -/
theorem heatSolution_l1_evolution_v62_candidate {d : ℕ} (h κ : ℝ) (hh : 0 < h)
    (hκ : 0 < κ) (f : Seq d) (hf : SeqMem h 1 f) :
    ∃ u : ℝ → FourierL1Carrier d,
      u 0 = physicalL1Coefficients h hh f hf ∧
      (∀ t ≥ 0, physicalL1Sequence h (u t) = heatSolution h κ f t) ∧
      (∀ t, HasDerivAt u (κ • convolutionGeneratorV59 h hh (u t)) t) ∧
      (∀ v : ℝ → FourierL1Carrier d, v 0 = physicalL1Coefficients h hh f hf →
        (∀ t ≥ 0, HasDerivAt v (κ • convolutionGeneratorV59 h hh (v t)) t) →
        ∀ t ≥ 0, v t = u t) := by
  let A := (convolutionGeneratorV59 (d:=d) h hh).restrictScalars ℝ
  let x := physicalL1Coefficients h hh f hf
  let u : ℝ → FourierL1Carrier d := fun t => boundedOrbitV59 A x (κ*t)
  have hD (t : ℝ) : HasDerivAt u (κ • convolutionGeneratorV59 h hh (u t)) t := by
    have H₀ : HasDerivAt (fun s : ℝ => κ*s) κ t := by
      simpa using (hasDerivAt_id t).const_mul κ
    have H := (boundedOrbit_derivative_v59_candidate A x (κ*t)).scomp t H₀
    simpa [u,A,Function.comp_def] using H
  have hu0 : u 0 = x := by
    change boundedOrbitV59 A x (κ*0) = x
    rw [mul_zero,boundedOrbit_zero_v59_candidate]
  refine ⟨u,hu0,?_,hD,?_⟩
  · intro t ht
    exact heatSolution_orbit_l1_v62_candidate h κ t hh hκ ht f hf
  · intro v hv hV t ht
    let B := κ • A
    exact (boundedOrbit_unique_v61_candidate B x v hv hV t ht).trans
      (boundedOrbit_unique_v61_candidate B x u hu0
        (fun s _ => hD s) t ht).symm

end Hartley
