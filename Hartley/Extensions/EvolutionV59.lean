import Hartley.Extensions.LaplacianHilbert
import Hartley.Extensions.FourierAlgebraComplete
import Mathlib.Analysis.SpecialFunctions.Exponential

open MeasureTheory
namespace Hartley

/-! Bounded-generator evolution on the concrete complete coefficient space.
The identification of these orbits with the manuscript kernels for every
exponent is a separate obligation. -/

noncomputable def convolutionGeneratorV59 {d : ℕ} (h : ℝ) (hh : 0 < h) :
    FourierL1Carrier d →L[ℂ] FourierL1Carrier d :=
  let a := physicalL1Coefficients h hh (latticeGenerator (d:=d) h)
    (latticeGenerator_mem_v50_candidate h hh)
  ({ toFun := physicalL1Product h hh a
     map_add' := physicalL1Product_add_right_v48_candidate h hh a
     map_smul' := fun c x => physicalL1Product_smul_right_v48_candidate h hh c a x } :
     FourierL1Carrier d →ₗ[ℂ] FourierL1Carrier d).mkContinuous ‖a‖
       (fun x => physicalL1Product_norm_candidate h hh a x)

theorem convolutionGenerator_sequence_v59_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (x : FourierL1Carrier d) :
    physicalL1Sequence h (convolutionGeneratorV59 h hh x) = laplacian h (physicalL1Sequence h x) := by
  change physicalL1Sequence h (physicalL1Product h hh (physicalL1Coefficients h hh _ _) x) = _
  rw [physicalL1Product_sequence_candidate,physicalL1_left_candidate,latticeGenerator_conv_v50_candidate h hh]

section Orbit
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def boundedOrbitV59 (A : E →L[ℝ] E) (x : E) (t : ℝ) : E :=
  NormedSpace.exp ℝ (t • A) x

omit [CompleteSpace E] in
theorem boundedOrbit_zero_v59_candidate (A : E →L[ℝ] E) (x : E) :
    boundedOrbitV59 A x 0 = x := by
  simp [boundedOrbitV59,NormedSpace.exp_zero]

theorem boundedOrbit_derivative_v59_candidate (A : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (boundedOrbitV59 A x) (A (boundedOrbitV59 A x t)) t := by
  let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E x
  have H := hasDerivAt_exp_smul_const' A t
  have J := ev.hasFDerivAt.comp_hasDerivAt t H
  simpa [boundedOrbitV59,ev,Function.comp_def,ContinuousLinearMap.mul_apply] using J

noncomputable def waveBlockV59 (A : E →L[ℝ] E) (c : ℝ) : E × E →L[ℝ] E × E :=
  (ContinuousLinearMap.snd ℝ E E).prod
    ((c^2 • A).comp (ContinuousLinearMap.fst ℝ E E))

omit [CompleteSpace E] in
theorem waveBlock_apply_v59_candidate (A : E →L[ℝ] E) (c : ℝ) (z : E × E) :
    waveBlockV59 A c z = (z.2,c^2 • A z.1) := by
  rfl

theorem waveOrbit_derivatives_v59_candidate (A : E →L[ℝ] E) (c : ℝ) (f g : E) (t : ℝ) :
    let u := boundedOrbitV59 (waveBlockV59 A c) (f,g)
    HasDerivAt (fun s => (u s).1) (u t).2 t ∧
    HasDerivAt (fun s => (u s).2) (c^2 • A (u t).1) t := by
  dsimp only
  have H := boundedOrbit_derivative_v59_candidate (waveBlockV59 A c) (f,g) t
  rw [waveBlock_apply_v59_candidate] at H
  constructor
  · simpa [Function.comp_def] using (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t H
  · simpa [Function.comp_def] using (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t H

theorem waveOrbit_initial_v59_candidate (A : E →L[ℝ] E) (c : ℝ) (f g : E) :
    (boundedOrbitV59 (waveBlockV59 A c) (f,g) 0).1 = f ∧
    HasDerivAt (fun t => (boundedOrbitV59 (waveBlockV59 A c) (f,g) t).1) g 0 := by
  refine ⟨by rw [boundedOrbit_zero_v59_candidate],?_⟩
  have H := (waveOrbit_derivatives_v59_candidate A c f g 0).1
  rwa [boundedOrbit_zero_v59_candidate] at H
end Orbit

/-- Real time derivative of the actual weighted l1 heat evolution. -/
theorem heatOrbit_derivative_v59_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (κ : ℝ) (x : FourierL1Carrier d) (t : ℝ) :
    let A := κ • (convolutionGeneratorV59 (d:=d) h hh).restrictScalars ℝ
    HasDerivAt (boundedOrbitV59 A x) (A (boundedOrbitV59 A x t)) t := by
  exact boundedOrbit_derivative_v59_candidate _ x t

end Hartley
