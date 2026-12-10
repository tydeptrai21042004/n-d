import Hartley.Extensions.KernelEvolutionV62
import Mathlib.Analysis.Calculus.ContDiff.Basic

open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Hartley

/-- Young closure on the complete physical domain, including the endpoint infinity. -/
theorem convF_mem_lp_v64_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (k f : Seq d) (hk : SeqMem h 1 k)
    (hf : SeqMem h p f) : SeqMem h p (convF h k f) := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  exact (fourier_young_bound h hh 1 p p (by simp [Targets.YoungAdmissible,hp])
    k f hk hf).trans_lt (ENNReal.mul_lt_top hk.2 hf.2)

/-- The first argument is additive even when the second argument is not in l1. -/
theorem convF_add_left_lp_v64_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (k l f : Seq d) (hk : SeqMem h 1 k)
    (hl : SeqMem h 1 l) (hf : SeqMem h p f) :
    convF h (k+l) f = convF h k f + convF h l f := by
  funext n
  have ha : Targets.YoungAdmissible 1 p p := by simp [Targets.YoungAdmissible,hp]
  unfold convF
  simp only [Pi.add_apply,add_mul]
  rw [(young_absolute_fourier h hh 1 p p ha k f hk hf n).tsum_add
    (young_absolute_fourier h hh 1 p p ha l f hl hf n),mul_add]

/-- Translation of the output is the same as translation of the first factor.
This is an affine reindexing, not a density argument. -/
theorem convF_shift_left_v64_candidate {d : ℕ} (h : ℝ) (k f : Seq d)
    (v : Lattice d) : convF h (fun n => k (n+v)) f =
      fun n => convF h k f (n+v) := by
  funext n
  unfold convF
  congr 1
  let e : Lattice d ≃ Lattice d := {
    toFun := fun m => m+v
    invFun := fun m => m-v
    left_inv := by
      intro m
      change (m+v)-v = m
      simp
    right_inv := by
      intro m
      change (m-v)+v = m
      simp }
  calc
    (∑' m, k (m+v)*f (n-m)) = ∑' m, k (e m)*f (n+v-e m) := by
      apply tsum_congr; intro m
      change k (m+v)*f (n-m) = k (m+v)*f (n+v-(m+v))
      rw [show n+v-(m+v)=n-m by abel]
    _ = _ := e.tsum_eq (fun m => k m*f (n+v-m))

/-- Apply the finite stencil to the kernel before convolution. Every series
used for additivity is absolutely convergent by the actual Young theorem. -/
theorem laplacian_conv_left_v64_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (k f : Seq d) (hk : SeqMem h 1 k)
    (hf : SeqMem h p f) : convF h (laplacian h k) f = laplacian h (convF h k f) := by
  classical
  let u : Fin d → Seq d := fun j => (fun n => k (n+basisVec j)) +
    (fun n => k (n+(-basisVec j))) + (-2:ℂ) • k
  have hshift (v : Lattice d) : SeqMem h 1 (fun n => k (n+v)) := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable,?_⟩
    change seqNorm h 1 (fun n => k (n+v)) < ⊤
    rw [lattice_shift_norm_candidate h hh 1 one_ne_zero v k]
    exact hk.2
  have hu (j : Fin d) : SeqMem h 1 (u j) :=
    ((hshift _).add (hshift _)).add (hk.const_smul (-2:ℂ))
  have hm (s : Finset (Fin d)) : SeqMem h 1 (∑ j ∈ s, u j) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact MemLp.zero
    | @insert j s hj ih => rw [Finset.sum_insert hj]; exact (hu j).add ih
  have hsum (s : Finset (Fin d)) : convF h (∑ j ∈ s, u j) f =
      ∑ j ∈ s, convF h (u j) f := by
    induction s using Finset.induction_on with
    | empty => ext n; simp [convF]
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj,
        convF_add_left_lp_v64_candidate h hh p hp _ _ f (hu j) (hm s) hf,ih]
  have he (j : Fin d) : convF h (u j) f =
      (fun n => convF h k f (n+basisVec j)) +
      (fun n => convF h k f (n+(-basisVec j))) + (-2:ℂ) • convF h k f := by
    unfold u
    rw [convF_add_left_lp_v64_candidate h hh p hp _ _ f
      ((hshift _).add (hshift _)) (hk.const_smul (-2:ℂ)) hf,
      convF_add_left_lp_v64_candidate h hh p hp _ _ f (hshift _) (hshift _) hf,
      convF_shift_left_v64_candidate,convF_shift_left_v64_candidate,convF_smul_left_candidate]
  have E : laplacian h k = ((h:ℂ)⁻¹^2) • (∑ j, u j) := by
    funext n
    simp only [laplacian,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,u,Pi.add_apply,sub_eq_add_neg]
    congr 1
    apply Finset.sum_congr rfl; intro j hj; ring
  rw [E,convF_smul_left_candidate,hsum]
  simp_rw [he]
  funext n
  simp only [laplacian,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.add_apply,sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl; intro j hj; ring

/-- Convolution against a fixed physical lp vector is a bounded linear map
from the complete normalized l1 carrier. No truncation of the lp vector. -/
noncomputable def kernelActionV64 {d : ℕ} (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : PhysicalLpV61 d h p) : FourierL1Carrier d →L[ℂ] PhysicalLpV61 d h p := by
  let T (x : FourierL1Carrier d) : PhysicalLpV61 d h p :=
    (convF_mem_lp_v64_candidate h hh p Fact.out _ _
      (physicalL1Sequence_mem_candidate h hh x) (Lp.memLp f)).toLp
      (convF h (physicalL1Sequence h x) (f : Seq d))
  have hT (x : FourierL1Carrier d) : (T x : Seq d) =
      convF h (physicalL1Sequence h x) (f : Seq d) := physicalLp_toLp_apply_v61_candidate h hh p _ _
  let L : FourierL1Carrier d →ₗ[ℂ] PhysicalLpV61 d h p := {
    toFun := T
    map_add' := by
      intro x y; apply Lp.ext
      rw [hT]
      have E : physicalL1Sequence h (x+y) = physicalL1Sequence h x + physicalL1Sequence h y := by
        funext n; simp [physicalL1Sequence,mul_add]
      rw [E,convF_add_left_lp_v64_candidate h hh p Fact.out _ _ _
        (physicalL1Sequence_mem_candidate h hh x) (physicalL1Sequence_mem_candidate h hh y) (Lp.memLp f),← hT x,← hT y]
      exact (Lp.coeFn_add (T x) (T y)).symm
    map_smul' := by
      intro c x; apply Lp.ext
      rw [hT]
      have E : physicalL1Sequence h (c • x) = c • physicalL1Sequence h x := by
        funext n; simp [physicalL1Sequence,smul_eq_mul]; ring
      rw [E,convF_smul_left_candidate,← hT x]
      exact (Lp.coeFn_smul c (T x)).symm }
  refine L.mkContinuous ‖f‖ (fun x => ?_)
  have H := fourier_young_bound h hh 1 p p (by simp [Targets.YoungAdmissible,(Fact.out : 1 ≤ p)])
    (physicalL1Sequence h x) (f : Seq d) (physicalL1Sequence_mem_candidate h hh x) (Lp.memLp f)
  rw [← hT x,physicalL1Sequence_norm_candidate h hh] at H
  have E (g : PhysicalLpV61 d h p) : ENNReal.ofReal ‖g‖ = seqNorm h p (g : Seq d) := by
    rw [seqNorm,← Lp.enorm_def,ofReal_norm_eq_enorm]
  change ‖T x‖ ≤ ‖f‖*‖x‖
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [E (T x),mul_comm ‖f‖,ENNReal.ofReal_mul (norm_nonneg _),E f]
  exact H

theorem kernelAction_apply_v64_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : PhysicalLpV61 d h p) (x : FourierL1Carrier d) :
    (kernelActionV64 h hh p f x : Seq d) = convF h (physicalL1Sequence h x) (f : Seq d) := by
  exact physicalLp_toLp_apply_v61_candidate h hh p _
    (convF_mem_lp_v64_candidate h hh p Fact.out _ _
      (physicalL1Sequence_mem_candidate h hh x) (Lp.memLp f))

theorem kernelAction_unit_v64_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : PhysicalLpV61 d h p) :
    kernelActionV64 h hh p f (physicalL1Unit h hh) = f := by
  apply Lp.ext
  rw [kernelAction_apply_v64_candidate,physicalL1Unit,physicalL1_left_candidate,convF_delta_left h hh]

theorem kernelAction_intertwine_v64_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : PhysicalLpV61 d h p) (x : FourierL1Carrier d) :
    kernelActionV64 h hh p f (convolutionGeneratorV59 h hh x) =
      physicalLaplacianV61 h hh p (kernelActionV64 h hh p f x) := by
  apply Lp.ext
  rw [kernelAction_apply_v64_candidate,convolutionGenerator_sequence_v59_candidate,
    physicalLaplacian_apply_v61_candidate,kernelAction_apply_v64_candidate]
  exact Filter.Eventually.of_forall (congrFun (laplacian_conv_left_v64_candidate h hh p Fact.out _ _
    (physicalL1Sequence_mem_candidate h hh x) (Lp.memLp f)))

/-- The actual heat kernel convolution equals the bounded exponential on
all physical lp spaces, even at infinity. -/
theorem heatSolution_orbit_lp_v64_candidate {d : ℕ} (h κ t : ℝ) (hh : 0 < h) (hκ : 0 < κ)
    (ht : 0 ≤ t) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : PhysicalLpV61 d h p) :
    ((boundedOrbitV59 ((physicalLaplacianV61 h hh p).restrictScalars ℝ) f (κ*t) : PhysicalLpV61 d h p) : Seq d) =
      heatSolution h κ (f : Seq d) t := by
  let A := (convolutionGeneratorV59 (d:=d) h hh).restrictScalars ℝ
  let B := (physicalLaplacianV61 (d:=d) h hh p).restrictScalars ℝ
  let L := (kernelActionV64 h hh p f).restrictScalars ℝ
  have H := boundedOrbit_intertwine_v61_candidate A B L
    (kernelAction_intertwine_v64_candidate h hh p f) (physicalL1Unit h hh) (κ*t) (mul_nonneg hκ.le ht)
  change kernelActionV64 h hh p f (boundedOrbitV59 A (physicalL1Unit h hh) (κ*t)) =
    boundedOrbitV59 B (kernelActionV64 h hh p f (physicalL1Unit h hh)) (κ*t) at H
  rw [kernelAction_unit_v64_candidate] at H
  change ((boundedOrbitV59 B f (κ*t) : PhysicalLpV61 d h p) : Seq d) = _
  change ((boundedOrbitV59 B f (κ*t) : PhysicalLpV61 d h p) : Seq d) =
    convF h (heatKernel h (κ*t)) (f : Seq d)
  rw [← H,kernelAction_apply_v64_candidate,heatKernel_orbit_v62_candidate h (κ*t) hh (mul_nonneg hκ.le ht)]

/-- All-p evolution candidate; global differentiable extension and uniqueness
against globally differentiable extensions of the nonnegative-time solution. -/
theorem heatSolution_lp_evolution_v64_candidate {d : ℕ} (h κ : ℝ) (hh : 0 < h) (hκ : 0 < κ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : PhysicalLpV61 d h p) :
    ∃ u : ℝ → PhysicalLpV61 d h p,
      u 0 = f ∧ (∀ t ≥ 0, (u t : Seq d) = heatSolution h κ (f : Seq d) t) ∧
      (∀ t, HasDerivAt u (κ • physicalLaplacianV61 h hh p (u t)) t) ∧
      Continuous (fun t => κ • physicalLaplacianV61 h hh p (u t)) ∧
      (∀ v : ℝ → PhysicalLpV61 d h p, v 0 = f →
        (∀ t ≥ 0, HasDerivAt v (κ • physicalLaplacianV61 h hh p (v t)) t) →
        ∀ t ≥ 0, v t = u t) := by
  let B := (physicalLaplacianV61 (d:=d) h hh p).restrictScalars ℝ
  let u := fun t : ℝ => boundedOrbitV59 B f (κ*t)
  have hD (t : ℝ) : HasDerivAt u (κ • physicalLaplacianV61 h hh p (u t)) t := by
    have H₀ : HasDerivAt (fun s : ℝ => κ*s) κ t := by
      simpa using (hasDerivAt_id t).const_mul κ
    have H := (boundedOrbit_derivative_v59_candidate B f (κ*t)).scomp t H₀
    simpa [u,B,Function.comp_def] using H
  have h0 : u 0 = f := by
    change boundedOrbitV59 B f (κ*0) = f
    rw [mul_zero,boundedOrbit_zero_v59_candidate]
  refine ⟨u,h0,?_,hD,?_,?_⟩
  · intro t ht; exact heatSolution_orbit_lp_v64_candidate h κ t hh hκ ht p f
  · exact continuous_const.smul ((physicalLaplacianV61 h hh p).continuous.comp
      (continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt))
  · intro v hv hV t ht
    let A := κ • B
    exact (boundedOrbit_unique_v61_candidate A f v hv hV t ht).trans
      (boundedOrbit_unique_v61_candidate A f u h0 (fun s _ => hD s) t ht).symm

/-- All printed clauses of thm:heat-eq, on the actual weighted Lp carrier.
The unique solution is on the closed time axis; a globally C1 representative
is constructed, but competitors need only within-set derivatives. -/
theorem heatEquationAll_v64_candidate {d : ℕ} (h κ : ℝ) (hh : 0 < h) (hκ : 0 < κ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Seq d) (hf : SeqMem h p f) :
    ∃ u : ℝ → PhysicalLpV61 d h p,
      (u 0 : Seq d) = f ∧ ContDiff ℝ 1 u ∧
      (∀ t ∈ Set.Ici (0:ℝ), HasDerivWithinAt u (κ • physicalLaplacianV61 h hh p (u t)) (Set.Ici 0) t) ∧
      (∀ v : ℝ → PhysicalLpV61 d h p, (v 0 : Seq d) = f →
        (∀ t ∈ Set.Ici (0:ℝ), HasDerivWithinAt v (κ • physicalLaplacianV61 h hh p (v t)) (Set.Ici 0) t) →
        ∀ t ≥ 0, v t = u t) ∧
      (∀ t ≥ 0, (u t : Seq d) = heatSolution h κ f t ∧
        (u t : Seq d) = convHF h (heatKernel h (κ*t)) f ∧
        seqNorm h p (u t : Seq d) ≤ seqNorm h p f) ∧
      (SeqMem h 2 f → ∀ t ≥ 0,
        hilbertTransform .joint h hh (u t : Seq d) =ᵐ[freqMeasure d h]
          fun y => heatSymbol h (κ*t) y * hilbertTransform .joint h hh f y) ∧
      (RealNonnegativeSeq f → ∀ t ≥ 0, RealNonnegativeSeq (u t : Seq d)) ∧
      (SeqMem h 1 f → ∀ t ≥ 0, (h:ℂ)^d * ∑' n, (u t : Seq d) n = (h:ℂ)^d * ∑' n, f n) := by
  let x : PhysicalLpV61 d h p := hf.toLp f
  have hx : (x : Seq d) = f := physicalLp_toLp_apply_v61_candidate h hh p f hf
  obtain ⟨u,h0,hrep,hD,hC,_⟩ := heatSolution_lp_evolution_v64_candidate h κ hh hκ p x
  have hrep' (t : ℝ) (ht : 0 ≤ t) : (u t : Seq d) = heatSolution h κ f t := by
    rw [hrep t ht,hx]
  refine ⟨u,by rw [h0,hx],?_,?_,?_,?_,?_,?_,?_⟩
  · apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t => (hD t).differentiableAt,?_⟩
    have E : deriv u = fun t => κ • physicalLaplacianV61 h hh p (u t) := by
      funext t; exact (hD t).deriv
    rw [E]; exact hC
  · intro t ht; exact (hD t).hasDerivWithinAt
  · intro v hv hV t ht
    have hv0 : v 0 = x := by
      apply Lp.ext; rw [hv,hx]
    let A := κ • (physicalLaplacianV61 (d:=d) h hh p).restrictScalars ℝ
    exact (boundedOrbit_unique_halfline_v64_candidate A x v hv0 hV t ht).trans
      (boundedOrbit_unique_halfline_v64_candidate A x u h0
        (fun s _ => (hD s).hasDerivWithinAt) t ht).symm
  · intro t ht
    refine ⟨hrep' t ht,?_,?_⟩
    · rw [hrep' t ht]; exact (heat_solution_mixed_v45_candidate h κ t hh hκ ht p Fact.out f hf).symm
    · rw [hrep' t ht]; exact (heatContraction_v45_candidate d h κ t p f hh hκ ht Fact.out hf).2
  · intro hf2 t ht; rw [hrep' t ht]; exact heatSolution_joint_L2_v49_candidate h κ t hh hκ ht f hf2
  · intro hfpos t ht; rw [hrep' t ht]; exact heat_solution_positive_v45_candidate h κ t hh hκ ht f hfpos
  · intro hf1 t ht; rw [hrep' t ht]; exact heat_solution_mass_v45_candidate h κ t hh hκ ht f hf1

end Hartley
