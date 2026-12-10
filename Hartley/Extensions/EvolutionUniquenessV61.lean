import Hartley.Extensions.EvolutionV59
import Hartley.Extensions.LaplacianBound
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Set
open scoped ENNReal BigOperators
namespace Hartley

section Orbit
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integrating factor for a solution of a bounded autonomous ODE. -/
theorem integrating_factor_derivative_v61_candidate (A : E →L[ℝ] E)
    (u : ℝ → E) (t : ℝ) (hu : HasDerivAt u (A (u t)) t) :
    HasDerivAt (fun s => NormedSpace.exp ℝ (s • (-A)) (u s)) 0 t := by
  have H := hasDerivAt_exp_smul_const (-A) t
  have J := H.clm_apply hu
  convert J using 1
  simp [ContinuousLinearMap.mul_apply, map_neg]

/-- Inverse of the integrating factor, obtained within the bounded operator algebra. -/
theorem integrating_factor_inverse_v61_candidate (A : E →L[ℝ] E) (t : ℝ) :
    NormedSpace.exp ℝ (t • A) * NormedSpace.exp ℝ (t • (-A)) = 1 := by
  have hc : Commute (t • A) (t • (-A)) := by
    change (t • A) * (t • (-A)) = (t • (-A)) * (t • A)
    rw [smul_neg, mul_neg, neg_mul]
  have hz : t • A + t • (-A) = 0 := by simp
  first
  | rw [← NormedSpace.exp_add_of_commute ℝ hc, hz, NormedSpace.exp_zero]
  | rw [← NormedSpace.exp_add_of_commute hc, hz, NormedSpace.exp_zero]
  | exact?

/-- Uniqueness on the closed nonnegative time axis, using derivatives
within that axis (including the right derivative at zero). -/
theorem boundedOrbit_unique_halfline_v64_candidate (A : E →L[ℝ] E) (x : E)
    (u : ℝ → E) (h0 : u 0 = x)
    (hu : ∀ s ∈ Set.Ici (0:ℝ), HasDerivWithinAt u (A (u s)) (Set.Ici 0) s)
    (t : ℝ) (ht : 0 ≤ t) : u t = boundedOrbitV59 A x t := by
  let w : ℝ → E := fun s => NormedSpace.exp ℝ (s • (-A)) (u s)
  have hw (s : ℝ) (hs : s ∈ Set.Ici (0:ℝ)) : HasDerivWithinAt w 0 (Set.Ici 0) s := by
    have H := (hasDerivAt_exp_smul_const (-A) s).hasDerivWithinAt (s := Set.Ici (0:ℝ))
    have J := H.clm_apply (hu s hs)
    convert J using 1
    simp [ContinuousLinearMap.mul_apply,map_neg]
  have hw0 : w 0 = x := by simp [w,h0,NormedSpace.exp_zero]
  have hconst : w t = w 0 := by
    apply (convex_Ici (0:ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    · intro s hs; exact (hw s hs).differentiableWithinAt
    · intro s hs
      have hU : UniqueDiffOn ℝ (Set.Ici (0:ℝ)) := by
        first | exact uniqueDiffOn_Ici | exact uniqueDiffOn_Ici _ | exact?
      have HD := (hw s hs).hasFDerivWithinAt.fderivWithin (hU s hs)
      simpa using HD
    · exact ht
    · exact le_rfl
  have H := congrArg (fun z => NormedSpace.exp ℝ (t • A) z) (hconst.trans hw0)
  change NormedSpace.exp ℝ (t • A) (NormedSpace.exp ℝ (t • (-A)) (u t)) = _ at H
  rw [← ContinuousLinearMap.mul_apply, integrating_factor_inverse_v61_candidate] at H
  simpa [boundedOrbitV59] using H

/-- Compatibility with the original global-derivative interface. -/
theorem boundedOrbit_unique_v61_candidate (A : E →L[ℝ] E) (x : E)
    (u : ℝ → E) (h0 : u 0 = x)
    (hu : ∀ s ≥ 0, HasDerivAt u (A (u s)) s) (t : ℝ) (ht : 0 ≤ t) :
    u t = boundedOrbitV59 A x t := by
  exact boundedOrbit_unique_halfline_v64_candidate A x u h0
    (fun s hs => (hu s hs).hasDerivWithinAt) t ht

/-- The first-order block problem has exactly one differentiable solution. -/
theorem waveBlock_unique_v61_candidate (A : E →L[ℝ] E) (c : ℝ) (f g : E)
    (u v : ℝ → E) (hu0 : u 0 = f) (hv0 : v 0 = g)
    (hu : ∀ s ≥ 0, HasDerivAt u (v s) s)
    (hv : ∀ s ≥ 0, HasDerivAt v (c^2 • A (u s)) s) (t : ℝ) (ht : 0 ≤ t) :
    (u t,v t) = boundedOrbitV59 (waveBlockV59 A c) (f,g) t := by
  apply boundedOrbit_unique_v61_candidate (waveBlockV59 A c) (f,g) (fun s => (u s,v s))
  · simp [hu0,hv0]
  · intro s hs
    rw [waveBlock_apply_v59_candidate]
    first | exact (hu s hs).prod (hv s hs) | exact (hu s hs).prodMk (hv s hs)
  · exact ht

/-- A continuous linear intertwiner carries a bounded-generator solution to
another bounded-generator solution, without an assumed exponential identity. -/
theorem boundedOrbit_intertwine_v61_candidate {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] E) (B : F →L[ℝ] F) (L : E →L[ℝ] F)
    (hL : ∀ z, L (A z) = B (L z)) (x : E) (t : ℝ) (ht : 0 ≤ t) :
    L (boundedOrbitV59 A x t) = boundedOrbitV59 B (L x) t := by
  apply boundedOrbit_unique_v61_candidate B (L x) (fun s => L (boundedOrbitV59 A x s))
  · rw [boundedOrbit_zero_v59_candidate]
  · intro s hs
    have H := L.hasFDerivAt.comp_hasDerivAt s (boundedOrbit_derivative_v59_candidate A x s)
    simpa [Function.comp_def,hL] using H
  · exact ht
end Orbit

/-- Weighted counting measure has no nonempty null sets when h>0. -/
theorem lattice_ae_eq_v61_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f g : Seq d) (H : f =ᵐ[latticeMeasure d h] g) : f = g := by
  have hw : ENNReal.ofReal (h^d) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hh d))
  unfold latticeMeasure at H
  have H' : f =ᵐ[Measure.count] g := by
    first
    | exact (Measure.ae_ennreal_smul_measure_iff hw).mp H
    | exact (Measure.ae_smul_measure_iff hw).mp H
    | rw [Filter.EventuallyEq, ae_iff] at H ⊢
      simpa only [Measure.smul_apply, smul_eq_mul, mul_eq_zero, hw, false_or] using H
  funext n
  exact (Measure.ae_count_iff.mp H') n

abbrev PhysicalLpV61 (d : ℕ) (h : ℝ) (p : ℝ≥0∞) := Lp ℂ p (latticeMeasure d h)

theorem physicalLp_toLp_apply_v61_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) (f : Seq d) (hf : SeqMem h p f) :
    ((hf.toLp f : PhysicalLpV61 d h p) : Seq d) = f :=
  lattice_ae_eq_v61_candidate h hh _ _ hf.coeFn_toLp

theorem laplacian_add_v61_candidate {d : ℕ} (h : ℝ) (f g : Seq d) :
    laplacian h (f+g) = laplacian h f + laplacian h g := by
  funext n
  simp only [laplacian,Pi.add_apply,← mul_add,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem laplacian_smul_v61_candidate {d : ℕ} (h : ℝ) (c : ℂ) (f : Seq d) :
    laplacian h (c • f) = c • laplacian h f := by
  funext n
  simp only [laplacian,Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm c, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Actual bounded Laplacian on the weighted Lp carrier (including p=∞). -/
noncomputable def physicalLaplacianV61 {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : PhysicalLpV61 d h p →L[ℂ] PhysicalLpV61 d h p := by
  let T : PhysicalLpV61 d h p → PhysicalLpV61 d h p := fun f =>
    (laplacian_lp_mem_candidate h hh p Fact.out (f : Seq d) (Lp.memLp f)).toLp
      (laplacian h (f : Seq d))
  have ht (f : PhysicalLpV61 d h p) : (T f : Seq d) = laplacian h (f : Seq d) :=
    physicalLp_toLp_apply_v61_candidate h hh p _ _
  let L : PhysicalLpV61 d h p →ₗ[ℂ] PhysicalLpV61 d h p := {
    toFun := T
    map_add' := by
      intro f g
      change T (f+g) = T f + T g
      apply Lp.ext
      rw [ht]
      have E := lattice_ae_eq_v61_candidate h hh _ _ (Lp.coeFn_add f g)
      rw [E,laplacian_add_v61_candidate,← ht f,← ht g]
      exact (Lp.coeFn_add (T f) (T g)).symm
    map_smul' := by
      intro c f
      change T (c • f) = c • T f
      apply Lp.ext
      rw [ht]
      have E := lattice_ae_eq_v61_candidate h hh _ _ (Lp.coeFn_smul c f)
      rw [E,laplacian_smul_v61_candidate,← ht f]
      exact (Lp.coeFn_smul c (T f)).symm }
  refine L.mkContinuous (4*(d:ℝ)/h^2) (fun f => ?_)
  have H := laplacian_lp_bound_candidate h hh p Fact.out (f : Seq d)
  change seqNorm h p (laplacian h (f : Seq d)) ≤ _ at H
  rw [← ht f] at H
  change eLpNorm (T f : Seq d) p _ ≤ _ at H
  have E (g : PhysicalLpV61 d h p) : ENNReal.ofReal ‖g‖ = seqNorm h p (g : Seq d) := by
    first | rw [seqNorm,← Lp.enorm_def,ofReal_norm_eq_enorm] | exact?
  have H' : ENNReal.ofReal ‖T f‖ ≤ ENNReal.ofReal (4*(d:ℝ)/h^2 * ‖f‖) := by
    rw [E (T f),ENNReal.ofReal_mul (by positivity), E f]
    exact H
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H'

theorem physicalLaplacian_apply_v61_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : PhysicalLpV61 d h p) :
    (physicalLaplacianV61 h hh p f : Seq d) = laplacian h (f : Seq d) := by
  exact physicalLp_toLp_apply_v61_candidate h hh p _ _

end Hartley
