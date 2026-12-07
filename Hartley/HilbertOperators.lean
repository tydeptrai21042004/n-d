import Hartley.FourierHYExtension
import Hartley.TensorReflectionSharp

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology InnerProductSpace
namespace Hartley

/-- Integrate against the conjugate of any bounded continuous kernel. -/
noncomputable def kernelInverseIntegral {d : ℕ} (h : ℝ)
    (G : Frequency d → ℂ) (K : Lattice d → Frequency d → ℂ) : Seq d :=
  fun n => ∫ y, G y * (starRingEnd ℂ) (K n y) ∂freqMeasure d h

set_option maxHeartbeats 2000000 in
/-- Conjugating a reflection mixture swaps a and b. This is the precise
inverse-kernel identity; the integrability assumption is checked below for L². -/
theorem inverse_kernel_mix_candidate {d : ℕ} (h : ℝ) (G : Frequency d → ℂ)
    (hG : Integrable G (freqMeasure d h)) (K : Lattice d → Frequency d → ℂ)
    (hK : ∀ n, Continuous (K n)) (M : ℝ) (hb : ∀ n y, ‖K n y‖ ≤ M)
    (r : Lattice d → Lattice d) :
    kernelInverseIntegral h G (fun n y => mix r (fun m => K m y) n) =
      unmix r (kernelInverseIntegral h G K) := by
  have ha : (starRingEnd ℂ) a = b := by apply Complex.ext <;> simp [a,b]
  have hb' : (starRingEnd ℂ) b = a := by apply Complex.ext <;> simp [a,b]
  have I (n : Lattice d) : Integrable (fun y => G y * (starRingEnd ℂ) (K n y)) (freqMeasure d h) := by
    have hc : Continuous (fun y => (starRingEnd ℂ) (K n y)) :=
      Complex.continuous_conj.comp (hK n)
    have hbK : ∃ C : ℝ, ∀ y : Frequency d, ‖(starRingEnd ℂ) (K n y)‖ ≤ C :=
      ⟨M, fun y => by simpa only [Complex.norm_conj] using hb n y⟩
    have hKm : AEStronglyMeasurable (fun y : Frequency d => (starRingEnd ℂ) (K n y))
        (freqMeasure d h) := hc.aestronglyMeasurable
    have J : Integrable (fun y : Frequency d => (starRingEnd ℂ) (K n y) * G y)
        (freqMeasure d h) := hG.bdd_mul (f := fun y : Frequency d => (starRingEnd ℂ) (K n y)) hKm hbK
    have E : (fun y : Frequency d => G y * (starRingEnd ℂ) (K n y)) =
        (fun y : Frequency d => (starRingEnd ℂ) (K n y) * G y) :=
      funext fun y => mul_comm _ _
    rw [E]
    exact J
  funext n
  unfold kernelInverseIntegral unmix
  have E : (fun y => G y * (starRingEnd ℂ) (mix r (fun m => K m y) n)) =
      fun y => b * (G y * (starRingEnd ℂ) (K n y)) +
        a * (G y * (starRingEnd ℂ) (K (r n) y)) := by
    funext y
    simp only [mix,map_add,map_mul,ha,hb']; ring
  rw [E,integral_add ((I n).const_mul b) ((I (r n)).const_mul a),
    integral_const_mul,integral_const_mul]

/-- The joint inverse on the whole integrable frequency domain. -/
theorem inverse_joint_from_fourier_candidate {d : ℕ} (h : ℝ) (G : Frequency d → ℂ)
    (hG : Integrable G (freqMeasure d h)) :
    inverseHartley h G = phiInv (inverseFourier h G) := by
  let K : Lattice d → Frequency d → ℂ := fun n y => fourierKernel (phase h n y)
  have E : (fun n y => mix Neg.neg (fun m => K m y) n) =
      fun n y => (cas (phase h n y) : ℂ) := by
    funext n y
    simp [mix,K,phase_neg_lattice,cas_fourier_kernel]
  have H := inverse_kernel_mix_candidate h G hG K
    (fun n => fourierKernel_continuous.comp (phase_continuous h n)) 1
    (fun n y => by simp [K,fourierKernel_norm]) Neg.neg
  rw [E] at H
  have EL : kernelInverseIntegral h G (fun n y => (cas (phase h n y) : ℂ)) =
      inverseHartley h G := by
    funext n
    simp only [kernelInverseIntegral, inverseHartley, Complex.conj_ofReal]
  have ER : kernelInverseIntegral h G K = inverseFourier h G := by
    funext n
    simp only [kernelInverseIntegral, K, inverseFourier, fourier_kernel_conjugate]
  rw [EL, ER] at H
  exact H

/-- Intermediate coordinate kernels are continuous; the same uniform bound
works for every set of transformed coordinates. -/
theorem hybrid_frequency_continuous_candidate {d : ℕ} (S : Finset (Fin d))
    (h : ℝ) (n : Lattice d) : Continuous (fun y => hybridKernel S h y n) := by
  classical
  unfold hybridKernel
  apply continuous_finset_prod
  intro j hj
  by_cases H : j ∈ S
  · simp only [hybridFactor,H,if_true,cas]; fun_prop
  · simp only [hybridFactor,H,if_false]
    exact fourierKernel_continuous.comp (by fun_prop)

noncomputable def inverseHybrid {d : ℕ} (S : Finset (Fin d)) (h : ℝ)
    (G : Frequency d → ℂ) : Seq d :=
  kernelInverseIntegral h G (fun n y => hybridKernel S h y n)

theorem inverseHybrid_insert_candidate {d : ℕ} (S : Finset (Fin d)) (j : Fin d)
    (hj : j ∉ S) (h : ℝ) (G : Frequency d → ℂ) (hG : Integrable G (freqMeasure d h)) :
    inverseHybrid (insert j S) h G = unmix (flip j) (inverseHybrid S h G) := by
  have H := inverse_kernel_mix_candidate h G hG (fun n y => hybridKernel S h y n)
    (hybrid_frequency_continuous_candidate S h) ((Real.sqrt 2)^d)
    (fun n y => hybrid_bound S h y n) (flip j)
  have E : (fun n y => mix (flip j) (fun m => hybridKernel S h y m) n) =
      fun n y => hybridKernel (insert j S) h y n := by
    funext n y
    exact congrFun (hybrid_mix_insert S j hj h y) n
  rw [E] at H
  exact H

/-- Iterating the conjugated kernel identity reverses the order of the
actual coordinate fold defining tensorPhiInv. -/
theorem inverseHybrid_fold_candidate {d : ℕ} (l : List (Fin d)) (hl : l.Nodup)
    (h : ℝ) (G : Frequency d → ℂ) (hG : Integrable G (freqMeasure d h)) :
    inverseHybrid l.toFinset h G = l.reverse.foldl (fun f j => unmix (flip j) f) (inverseFourier h G) := by
  classical
  induction l with
  | nil =>
    funext n
    simp [inverseHybrid,kernelInverseIntegral,hybrid_empty,inverseFourier,fourier_kernel_conjugate]
  | cons j l ih =>
    have hj : j ∉ l.toFinset := by simpa using (List.nodup_cons.mp hl).1
    rw [List.toFinset_cons, inverseHybrid_insert_candidate _ _ hj h G hG,
      ih (List.nodup_cons.mp hl).2,List.reverse_cons,List.foldl_append]
    rfl

theorem inverse_sep_from_fourier_candidate {d : ℕ} (h : ℝ) (G : Frequency d → ℂ)
    (hG : Integrable G (freqMeasure d h)) :
    inverseSep h G = tensorPhiInv (inverseFourier h G) := by
  classical
  let l := List.ofFn (fun j : Fin d => j)
  have hl : l.Nodup := by
    change (List.ofFn (fun j : Fin d => j)).Pairwise (fun i j => i ≠ j)
    rw [List.pairwise_ofFn]
    intro i j hij
    exact ne_of_lt hij
  have hu : l.toFinset = Finset.univ := by ext j; simp [l]
  have H := inverseHybrid_fold_candidate l hl h G hG
  rw [hu] at H
  have EL : inverseHybrid Finset.univ h G = inverseSep h G := by
    funext n
    simp only [inverseHybrid, kernelInverseIntegral, hybrid_full, map_prod,
      Complex.conj_ofReal, inverseSep]
  rw [EL] at H
  simpa [tensorPhiInv, l] using H

/-- Square-integrable frequency data are integrable because physical mass
h^{-d} is finite. No pointwise Fourier convergence is required. -/
theorem physicalL2_integrable_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (G : PhysicalL2 d h) : Integrable (G : Frequency d → ℂ) (freqMeasure d h) := by
  letI : IsFiniteMeasure (freqMeasure d h) := ⟨by
    rw [physical_frequency_mass_candidate d h hh]; exact ENNReal.ofReal_lt_top⟩
  exact MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.memLp G)

/-- The actual L²-valued joint transform equals F composed with phi. -/
theorem joint_hilbert_operator_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 2 f) :
    weightedSynthesis .joint h hh f hf =
      weightedSynthesis .fourier h hh (phi f) (reflection_mem_two h hh f hf).1 := by
  let G := weightedSynthesis .joint h hh f hf
  have J := weightedSynthesis_inverse_candidate .joint h hh f hf
  rw [physicalInverse_joint_candidate, inverse_joint_from_fourier_candidate h G (physicalL2_integrable_candidate h hh G)] at J
  have E : physicalInverse .fourier h G = phi f := by
    rw [physicalInverse_fourier_candidate]
    exact (phi_inverse' (inverseFourier h G)).symm.trans (congrArg phi J)
  obtain ⟨hg,H⟩ := physicalInverse_mem_and_right_candidate .fourier h hh G
  exact (by simpa only [E] using H : weightedSynthesis .fourier h hh (phi f) (reflection_mem_two h hh f hf).1 = G).symm

/-- The actual L²-valued separable transform equals F composed with tensorPhi. -/
theorem sep_hilbert_operator_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 2 f) :
    weightedSynthesis .separable h hh f hf =
      weightedSynthesis .fourier h hh (tensorPhi f) (reflection_mem_two h hh f hf).2.2.1 := by
  let G := weightedSynthesis .separable h hh f hf
  have J := weightedSynthesis_inverse_candidate .separable h hh f hf
  rw [physicalInverse_sep_candidate, inverse_sep_from_fourier_candidate h G (physicalL2_integrable_candidate h hh G)] at J
  have E : physicalInverse .fourier h G = tensorPhi f := by
    rw [physicalInverse_fourier_candidate]
    exact (tensor_inverse' (inverseFourier h G)).symm.trans (congrArg tensorPhi J)
  obtain ⟨hg,H⟩ := physicalInverse_mem_and_right_candidate .fourier h hh G
  exact (by simpa only [E] using H : weightedSynthesis .fourier h hh (tensorPhi f) (reflection_mem_two h hh f hf).2.2.1 = G).symm

/-- Weighted Hilbert reflection represented by an actual unitary operator
on the normalized coefficient space, rather than only by pointwise norms. -/
noncomputable def hilbertReflection {d : ℕ} (k : HilbertKernel) (h : ℝ) (hh : 0 < h) :
    CoefficientL2 d ≃ₗᵢ[ℂ] CoefficientL2 d :=
  (completePhysicalUnitary k h hh).trans (completePhysicalUnitary .fourier h hh).symm

theorem hilbertReflection_joint_apply_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 2 f) :
    hilbertReflection .joint h hh (weightedCoefficients h hh f hf) =
      weightedCoefficients h hh (phi f) (reflection_mem_two h hh f hf).1 := by
  apply (completePhysicalUnitary .fourier h hh).injective
  change (completePhysicalUnitary .fourier h hh) ((completePhysicalUnitary .fourier h hh).symm
    (completePhysicalUnitary .joint h hh (weightedCoefficients h hh f hf))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact joint_hilbert_operator_candidate h hh f hf

theorem hilbertReflection_sep_apply_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 2 f) :
    hilbertReflection .separable h hh (weightedCoefficients h hh f hf) =
      weightedCoefficients h hh (tensorPhi f) (reflection_mem_two h hh f hf).2.2.1 := by
  apply (completePhysicalUnitary .fourier h hh).injective
  change (completePhysicalUnitary .fourier h hh) ((completePhysicalUnitary .fourier h hh).symm
    (completePhysicalUnitary .separable h hh (weightedCoefficients h hh f hf))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact sep_hilbert_operator_candidate h hh f hf

theorem hilbertReflection_joint_inverse_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 2 f) :
    (hilbertReflection .joint h hh).symm (weightedCoefficients h hh f hf) =
      weightedCoefficients h hh (phiInv f) (reflection_mem_two h hh f hf).2.1 := by
  apply (hilbertReflection .joint h hh).injective
  rw [LinearIsometryEquiv.apply_symm_apply,hilbertReflection_joint_apply_candidate]
  apply Subtype.ext
  funext n
  change weightedCoefficients h hh f hf n =
    weightedCoefficients h hh (phi (phiInv f)) _ n
  simp only [weightedCoefficients_apply, phi_inverse']

theorem hilbertReflection_sep_inverse_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 2 f) :
    (hilbertReflection .separable h hh).symm (weightedCoefficients h hh f hf) =
      weightedCoefficients h hh (tensorPhiInv f) (reflection_mem_two h hh f hf).2.2.2 := by
  apply (hilbertReflection .separable h hh).injective
  rw [LinearIsometryEquiv.apply_symm_apply,hilbertReflection_sep_apply_candidate]
  apply Subtype.ext
  funext n
  change weightedCoefficients h hh f hf n =
    weightedCoefficients h hh (tensorPhi (tensorPhiInv f)) _ n
  simp only [weightedCoefficients_apply, tensor_inverse']

theorem hilbertReflection_adjoint_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ) (hh : 0 < h) :
    ContinuousLinearMap.adjoint (hilbertReflection (d := d) k h hh : CoefficientL2 d →L[ℂ] CoefficientL2 d) =
      ((hilbertReflection (d := d) k h hh).symm : CoefficientL2 d →L[ℂ] CoefficientL2 d) :=
  (hilbertReflection (d := d) k h hh).adjoint_eq_symm

/-- The extra algebraic form of the inverse in the printed theorem. -/
theorem phiInv_explicit_candidate {d : ℕ} (f : Seq d) (n : Lattice d) :
    phiInv f n = -Complex.I * (a * f n - b * f (-n)) := by
  change b * f n + a * f (-n) = _
  have A : -Complex.I * a = b := by apply Complex.ext <;> norm_num [a,b,Complex.mul_re,Complex.mul_im]
  have B : Complex.I * b = a := by apply Complex.ext <;> norm_num [a,b,Complex.mul_re,Complex.mul_im]
  calc
    _ = (-Complex.I * a) * f n + (Complex.I * b) * f (-n) := by rw [A,B]
    _ = _ := by ring

/-- Explicit l² representations and inverse/adjoint clauses; domain norms
remain the separate existing sharpPhiNorms target. -/
def Targets.HilbertOperatorRepresentation : Prop := ∀ (d : ℕ) (h : ℝ) (hh : 0 < h),
    (∀ (f : Seq d) (hf : SeqMem h 2 f),
      weightedSynthesis .joint h hh f hf = weightedSynthesis .fourier h hh (phi f) (reflection_mem_two h hh f hf).1 ∧
      weightedSynthesis .separable h hh f hf = weightedSynthesis .fourier h hh (tensorPhi f) (reflection_mem_two h hh f hf).2.2.1 ∧
      hilbertReflection .joint h hh (weightedCoefficients h hh f hf) = weightedCoefficients h hh (phi f) (reflection_mem_two h hh f hf).1 ∧
      hilbertReflection .separable h hh (weightedCoefficients h hh f hf) = weightedCoefficients h hh (tensorPhi f) (reflection_mem_two h hh f hf).2.2.1 ∧
      (hilbertReflection .joint h hh).symm (weightedCoefficients h hh f hf) = weightedCoefficients h hh (phiInv f) (reflection_mem_two h hh f hf).2.1 ∧
      (hilbertReflection .separable h hh).symm (weightedCoefficients h hh f hf) = weightedCoefficients h hh (tensorPhiInv f) (reflection_mem_two h hh f hf).2.2.2) ∧
    (∀ k : HilbertKernel, ContinuousLinearMap.adjoint (hilbertReflection (d := d) k h hh : CoefficientL2 d →L[ℂ] CoefficientL2 d) =
      ((hilbertReflection (d := d) k h hh).symm : CoefficientL2 d →L[ℂ] CoefficientL2 d))

theorem hilbertOperatorRepresentation_candidate : Targets.HilbertOperatorRepresentation := by
  intro d h hh
  exact ⟨fun f hf => ⟨joint_hilbert_operator_candidate h hh f hf,sep_hilbert_operator_candidate h hh f hf,
    hilbertReflection_joint_apply_candidate h hh f hf,hilbertReflection_sep_apply_candidate h hh f hf,
    hilbertReflection_joint_inverse_candidate h hh f hf,hilbertReflection_sep_inverse_candidate h hh f hf⟩,
    fun k => hilbertReflection_adjoint_candidate k h hh⟩

example : Targets.HilbertOperatorRepresentation := hilbertOperatorRepresentation_candidate

/-- The actual reflection maps are linear on raw sequences; their restrictions
are bounded on the weighted domains by the existing norm inequalities. -/
def SequenceLinear {d : ℕ} (A : Seq d → Seq d) : Prop :=
  (∀ f g, A (f + g) = A f + A g) ∧ (∀ (c : ℂ) f, A (c • f) = c • A f)

theorem mix_sequence_linear_candidate {d : ℕ} (r : Lattice d → Lattice d) :
    SequenceLinear (mix r) := by
  constructor
  · intro f g; funext n; simp [mix,Pi.add_apply]; ring
  · intro c f; funext n; simp [mix,Pi.smul_apply,smul_eq_mul]; ring

theorem unmix_sequence_linear_candidate {d : ℕ} (r : Lattice d → Lattice d) :
    SequenceLinear (unmix r) := by
  constructor
  · intro f g; funext n; simp [unmix,Pi.add_apply]; ring
  · intro c f; funext n; simp [unmix,Pi.smul_apply,smul_eq_mul]; ring

theorem fold_sequence_linear_candidate {d : ℕ} {J : Type*} (A : J → Seq d → Seq d)
    (hA : ∀ j, SequenceLinear (A j)) (l : List J) :
    SequenceLinear (fun f => l.foldl (fun g j => A j g) f) := by
  induction l with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | cons j l ih =>
    constructor
    · intro f g; simp only [List.foldl_cons]; rw [(hA j).1]; exact ih.1 _ _
    · intro c f; simp only [List.foldl_cons]; rw [(hA j).2]; exact ih.2 _ _

theorem reflection_sequence_linear_candidate (d : ℕ) :
    SequenceLinear (@phi d) ∧ SequenceLinear (@phiInv d) ∧
      SequenceLinear (@tensorPhi d) ∧ SequenceLinear (@tensorPhiInv d) := by
  exact ⟨mix_sequence_linear_candidate Neg.neg,unmix_sequence_linear_candidate Neg.neg,
    fold_sequence_linear_candidate (fun j => mix (flip j)) (fun j => mix_sequence_linear_candidate _) _,
    fold_sequence_linear_candidate (fun j => unmix (flip j)) (fun j => unmix_sequence_linear_candidate _) _⟩

theorem coordinate_unmix_comm_candidate {d : ℕ} (j k : Fin d) (f : Seq d) :
    unmix (flip j) (unmix (flip k) f) = unmix (flip k) (unmix (flip j) f) := by
  funext n
  simp only [unmix,flip_comm j k n]
  ring

/-- All printed operator-representation clauses, with the weighted domain,
sharp constants, unitary extensions and concrete inverse formulas. -/
def Targets.OperatorRepresentationAll : Prop :=
  Targets.OperatorRepresentation ∧ Targets.SharpPhiNorms ∧ Targets.HilbertOperatorRepresentation ∧
  (∀ (d : ℕ) (h : ℝ), 0 < h → ∀ f : Seq d, SeqMem h 1 f → ∀ y : Frequency d,
    jointHartley h f y = a * fourier h f y + b * fourier h f (-y) ∧
    fourier h f y = b * jointHartley h f y + a * jointHartley h f (-y)) ∧
  (∀ d : ℕ, SequenceLinear (@phi d) ∧ SequenceLinear (@phiInv d) ∧
      SequenceLinear (@tensorPhi d) ∧ SequenceLinear (@tensorPhiInv d)) ∧
  (∀ (d : ℕ) (h : ℝ) (p : ℝ≥0∞), 0 < h → 1 ≤ p → ∀ f : Seq d, SeqMem h p f →
    SeqMem h p (phi f) ∧ SeqMem h p (phiInv f) ∧ SeqMem h p (tensorPhi f) ∧ SeqMem h p (tensorPhiInv f) ∧
    phiInv (phi f) = f ∧ phi (phiInv f) = f ∧ tensorPhiInv (tensorPhi f) = f ∧ tensorPhi (tensorPhiInv f) = f ∧
    seqNorm h p (phi f) ≤ reflectionBound p * seqNorm h p f ∧
    seqNorm h p (phiInv f) ≤ reflectionBound p * seqNorm h p f ∧
    seqNorm h p (tensorPhi f) ≤ (reflectionBound p)^d * seqNorm h p f ∧
    seqNorm h p (tensorPhiInv f) ≤ (reflectionBound p)^d * seqNorm h p f) ∧
  (∀ (d : ℕ) (f : Seq d) (n : Lattice d), phiInv f n = -Complex.I * (a * f n - b * f (-n)))

theorem operatorRepresentationAll_candidate : Targets.OperatorRepresentationAll := by
  refine ⟨operatorRepresentation_candidate,sharpPhiNorms_all_candidate,hilbertOperatorRepresentation_candidate,
    ?_,reflection_sequence_linear_candidate,?_,fun d f n => phiInv_explicit_candidate f n⟩
  · intro d h hh f hf y
    exact ⟨joint_series_conversion h f (seqMem_one_summable h hh f hf) y,fourier_from_joint h hh f hf y⟩
  · intro d h p hh hp f hf
    have hp0 := ne_of_gt (zero_lt_one.trans_le hp)
    obtain ⟨A,B,C,D⟩ := reflection_mem_all_candidate h hh p hp0 f hf
    exact ⟨A,B,C,D,phi_inverse f,phi_inverse' f,tensor_inverse f,tensor_inverse' f,
      reflection_upper_all_candidate h hh p hp0 f⟩

example : Targets.OperatorRepresentationAll := operatorRepresentationAll_candidate
end Hartley
