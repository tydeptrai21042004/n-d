import Hartley.UniformTransforms
import Mathlib.Analysis.Fourier.AddCircleMulti

open scoped BigOperators ENNReal
open MeasureTheory
namespace Hartley

noncomputable section

attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Normalized quotient torus with the same lattice indices as the manuscript.
The h-dependent change of variables to freqMeasure is a separate obligation. -/
abbrev UnitTorusL2 (d : ℕ) := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))

noncomputable def torusBasis (d : ℕ) : HilbertBasis (Lattice d) ℂ (UnitTorusL2 d) :=
  UnitAddTorus.mFourierBasis

/-- Fourier synthesis is the inverse of the normalized torus coefficient map.
This uses Mathlib's Hilbert basis rather than introducing a completeness hypothesis. -/
noncomputable def torusSynthesis (d : ℕ) := (torusBasis d).repr.symm

theorem torusBasis_orthonormal (d : ℕ) :
    Orthonormal ℂ (UnitAddTorus.mFourierLp (d := Fin d) 2) :=
  UnitAddTorus.orthonormal_mFourier

theorem torusBasis_coefficient {d : ℕ} (G : UnitTorusL2 d) (n : Lattice d) :
    (torusBasis d).repr G n = UnitAddTorus.mFourierCoeff G n :=
  UnitAddTorus.mFourierBasis_repr G n

theorem torus_synthesis_analysis {d : ℕ} (G : UnitTorusL2 d) :
    torusSynthesis d ((torusBasis d).repr G) = G := by
  simp [torusSynthesis]

theorem torus_synthesis_norm {d : ℕ} (G : UnitTorusL2 d) :
    ‖(torusBasis d).repr G‖ = ‖G‖ :=
  (torusBasis d).repr.norm_map G

theorem torus_series_L2 {d : ℕ} (G : UnitTorusL2 d) :
    HasSum (fun n : Lattice d => UnitAddTorus.mFourierCoeff G n •
      UnitAddTorus.mFourierLp 2 n) G :=
  UnitAddTorus.hasSum_mFourier_series_L2 G

theorem torus_parseval_sq {d : ℕ} (G : UnitTorusL2 d) :
    HasSum (fun n : Lattice d => ‖UnitAddTorus.mFourierCoeff G n‖^2)
      (∫ y, ‖G y‖^2) :=
  UnitAddTorus.hasSum_sq_mFourierCoeff G

end

end Hartley
