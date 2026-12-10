import Hartley.Extensions.LaplacianEnergyV69

open MeasureTheory Filter
open scoped ENNReal BigOperators InnerProductSpace
namespace Hartley

local instance : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- The two actual Hilbert carriers are isometric by coefficient scaling.
Use the existing pointwise representatives, not a new abstract model. -/
noncomputable def physicalToCoefficientsV70 {d : ℕ} (h : ℝ) (hh : 0 < h) :
    PhysicalLpV61 d h 2 →L[ℂ] CoefficientL2 d := by
  let W (x : PhysicalLpV61 d h 2) := weightedCoefficients h hh (x:Seq d) (Lp.memLp x)
  let L : PhysicalLpV61 d h 2 →ₗ[ℂ] CoefficientL2 d := {
    toFun := W
    map_add' := by
      intro x y; ext n
      change W (x+y) n = W x n + W y n
      simp only [W,weightedCoefficients_apply]
      rw [congrFun (lattice_ae_eq_v61_candidate h hh _ _ (Lp.coeFn_add x y)) n]
      simp only [Pi.add_apply]; ring
    map_smul' := by
      intro c x; ext n
      change W (c • x) n = c * W x n
      simp only [W,weightedCoefficients_apply]
      rw [congrFun (lattice_ae_eq_v61_candidate h hh _ _ (Lp.coeFn_smul c x)) n]
      simp only [Pi.smul_apply,smul_eq_mul]; ring }
  refine L.mkContinuous 1 (fun x => ?_)
  have H := weightedCoefficients_norm_candidate h hh (x:Seq d) (Lp.memLp x)
  rw [seqNorm,← Lp.enorm_def,← ofReal_norm_eq_enorm] at H
  have E := congrArg ENNReal.toReal H
  simp only [ENNReal.toReal_ofReal (norm_nonneg _)] at E
  simp [L,W,E]

theorem physicalToCoefficients_sequence_v70_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (x : PhysicalLpV61 d h 2) :
    unweightedCoefficients h (physicalToCoefficientsV70 h hh x) = (x:Seq d) := by
  change unweightedCoefficients h (weightedCoefficients h hh (x:Seq d) (Lp.memLp x)) = _
  exact unweighted_weighted_v54_candidate h hh _ _

theorem unweightedCoefficients_injective_v70_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) :
    Function.Injective (unweightedCoefficients (d:=d) h) := by
  intro x y H
  ext n
  have J := congrFun H n
  change (Real.sqrt (h^d):ℂ)⁻¹ * x n = (Real.sqrt (h^d):ℂ)⁻¹ * y n at J
  exact mul_left_cancel₀ (inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 (pow_pos hh d)).ne')) J

/-- Same negative generator as in the spectral proposition, now connected
by a bounded intertwiner to the actual L2 exponential already constructed. -/
theorem laplacian_coeff_orbit_v70_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (A : CoefficientL2 d →L[ℂ] CoefficientL2 d)
    (hA : ∀ x, unweightedCoefficients h (A x) = -laplacian h (unweightedCoefficients h x))
    (x : CoefficientL2 d) (t : ℝ) (ht : 0 ≤ t) :
    unweightedCoefficients h (boundedOrbitV59 ((-A).restrictScalars ℝ) x t) =
      convF h (unweightedCoefficients h x) (heatKernel h t) := by
  letI : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let f := unweightedCoefficients h x
  let hf := unweightedCoefficients_mem_candidate h hh x
  let z : PhysicalLpV61 d h 2 := hf.toLp f
  let L := physicalToCoefficientsV70 (d:=d) h hh
  have hz : (z:Seq d) = f := physicalLp_toLp_apply_v61_candidate h hh 2 f hf
  have hLz : L z = x := by
    apply unweightedCoefficients_injective_v70_candidate h hh
    rw [physicalToCoefficients_sequence_v70_candidate,hz]
  have hL (u : PhysicalLpV61 d h 2) : L (physicalLaplacianV61 h hh 2 u) = -A (L u) := by
    apply unweightedCoefficients_injective_v70_candidate h hh
    rw [physicalToCoefficients_sequence_v70_candidate,physicalLaplacian_apply_v61_candidate]
    have H : unweightedCoefficients h (-A (L u)) = -unweightedCoefficients h (A (L u)) := by
      funext n; simp [unweightedCoefficients,mul_neg]
    rw [H,hA,neg_neg,physicalToCoefficients_sequence_v70_candidate]
  have E := boundedOrbit_intertwine_v61_candidate
    ((physicalLaplacianV61 h hh 2).restrictScalars ℝ) ((-A).restrictScalars ℝ)
    (L.restrictScalars ℝ) hL z t ht
  change L _ = boundedOrbitV59 ((-A).restrictScalars ℝ) (L z) t at E
  rw [hLz] at E
  rw [← E,physicalToCoefficients_sequence_v70_candidate]
  exact (heatKernel_L2_exponential_v66_candidate h t hh ht f hf).1

/-- Full printed Laplacian result, in the weighted coefficient model.
The energy is written with the paper's first-argument-linear pairing. The
Fourier operator conjugacy is expressed as equality of L2 representatives. -/
theorem laplacianAll_v70_candidate (d : ℕ) (h : ℝ) (hd : 0 < d) (hh : 0 < h) :
    (∀ y : Frequency d,
      let r := omega h y - (∑ j, (y j)^2) + h^2/12*(∑ j, (y j)^4)
      |r| ≤ h^4/360*(∑ j, (y j)^6) ∧
      h^4/360*(∑ j, (y j)^6) ≤ h^4/360*(∑ j, (y j)^2)^3) ∧
    ∃ A : CoefficientL2 d →L[ℂ] CoefficientL2 d,
      (∀ x, unweightedCoefficients h (A x) = -laplacian h (unweightedCoefficients h x)) ∧
      ContinuousLinearMap.adjoint A = A ∧
      spectrum ℂ A = Complex.ofReal '' Set.Icc 0 (4*(d:ℝ)/h^2) ∧
      ‖A‖ = 4*(d:ℝ)/h^2 ∧
      (∀ x : CoefficientL2 d,
        (completePhysicalUnitary .fourier h hh (A x) : Frequency d → ℂ) =ᵐ[freqMeasure d h]
          fun y => (omega h y:ℂ)*completePhysicalUnitary .fourier h hh x y) ∧
      (∀ f : Seq d, SeqMem h 2 f →
        (h:ℂ)^d * (∑' n, (-laplacian h f n)*(starRingEnd ℂ) (f n)) =
          ((h^d/h^2 * ∑ j : Fin d, ∑' n, ‖f (n+basisVec j)-f n‖^2 : ℝ):ℂ) ∧
        0 ≤ ((h:ℂ)^d * (∑' n, (-laplacian h f n)*(starRingEnd ℂ) (f n))).re) ∧
      (let B := (-A).restrictScalars ℝ
       (∀ s t : ℝ, NormedSpace.exp ℝ ((s+t) • B) = NormedSpace.exp ℝ (s • B)*NormedSpace.exp ℝ (t • B)) ∧
       Continuous (fun t : ℝ => NormedSpace.exp ℝ (t • B)) ∧
       HasDerivAt (fun t : ℝ => NormedSpace.exp ℝ (t • B)) B 0 ∧
       ∀ t ≥ 0, ∀ x : CoefficientL2 d,
         let u := boundedOrbitV59 B x t
         let f := unweightedCoefficients h x
         (completePhysicalUnitary .fourier h hh u : Frequency d → ℂ) =ᵐ[freqMeasure d h]
           (fun y => heatSymbol h t y*completePhysicalUnitary .fourier h hh x y) ∧
         ENNReal.ofReal (Real.exp (-4*(d:ℝ)*t/h^2))*seqNorm h 2 f ≤ seqNorm h 2 (unweightedCoefficients h u) ∧
         seqNorm h 2 (unweightedCoefficients h u) ≤ seqNorm h 2 f) := by
  refine ⟨laplacian_taylor_v69_candidate h hh,?_⟩
  obtain ⟨A,hA,hself,hsp,hn⟩ := laplacian_spectral_core_v57_candidate d h hd hh
  refine ⟨A,hA,hself,hsp,hn,?_,?_,?_⟩
  · intro x
    let f := unweightedCoefficients h x
    have hf := unweightedCoefficients_mem_candidate h hh x
    have hl := laplacian_lp_mem_candidate h hh 2 (by norm_num) f hf
    have E := laplacian_Fourier_L2_v50_candidate h hh f hf
    have hx : weightedCoefficients h hh f hf = x := weightedCoefficients_surjective_candidate h hh x
    have ha : weightedCoefficients h hh (laplacian h f) hl = -A x := by
      apply unweightedCoefficients_injective_v70_candidate h hh
      rw [unweighted_weighted_v54_candidate]
      have N : unweightedCoefficients h (-A x) = -unweightedCoefficients h (A x) := by funext n; simp [unweightedCoefficients,mul_neg]
      rw [N,hA,neg_neg]
    rw [hilbertTransform_of_mem _ _ _ _ hl,hilbertTransform_of_mem _ _ _ _ hf,
      weightedSynthesis,weightedSynthesis,ha,hx,← completePhysicalUnitary_apply_candidate,
      ← completePhysicalUnitary_apply_candidate] at E
    rw [map_neg] at E
    filter_upwards [E,Lp.coeFn_neg (completePhysicalUnitary .fourier h hh (A x))] with y hy hneg
    rw [hneg] at hy
    exact neg_injective (by simpa only [neg_mul] using hy)
  · intro f hf
    exact ⟨laplacian_energy_v69_candidate h hh f hf,laplacian_energy_nonnegative_v69_candidate h hh f hf⟩
  · dsimp only
    let B := (-A).restrictScalars ℝ
    refine ⟨boundedOrbit_semigroup_v69_candidate B,?_,?_,?_⟩
    · exact continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_exp_smul_const' B t).continuousAt)
    · change HasDerivAt (fun t : ℝ => NormedSpace.exp ℝ (t • B)) B 0
      simpa only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul] using
        hasDerivAt_exp_smul_const' B (0:ℝ)
    · intro t ht x
      let u := boundedOrbitV59 B x t
      let f := unweightedCoefficients h x
      have hf := unweightedCoefficients_mem_candidate h hh x
      have hk := heatKernel_mem_symbol_v45_candidate (d:=d) h t hh ht
      have hu := laplacian_coeff_orbit_v70_candidate h hh A hA x t ht
      have hm := fourier_conv_mem_two_candidate h hh f (heatKernel h t) hf hk.1
      have E := fourier_hilbert_multiplier_candidate h hh f (heatKernel h t) hf hk.1
      have hx : weightedCoefficients h hh f hf = x := weightedCoefficients_surjective_candidate h hh x
      have hU : weightedCoefficients h hh (convF h f (heatKernel h t)) hm = u := by
        apply unweightedCoefficients_injective_v70_candidate h hh
        rw [unweighted_weighted_v54_candidate,hu]
      rw [hilbertTransform_of_mem _ _ _ _ hm,hilbertTransform_of_mem _ _ _ _ hf,
        weightedSynthesis,weightedSynthesis,hU,hx,← completePhysicalUnitary_apply_candidate,
        ← completePhysicalUnitary_apply_candidate,hk.2] at E
      refine ⟨?_,?_⟩
      · filter_upwards [E] with y hy
        rw [hy,mul_comm]
      · rw [hu]; exact heatKernel_L2_two_sided_v49_candidate h t hh ht f hf

end Hartley
