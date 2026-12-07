import Hartley.PhysicalTotality
import Mathlib.Analysis.InnerProductSpace.Adjoint

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology InnerProductSpace
namespace Hartley

/-- Recover the physical lattice coefficients from an ordinary l2 vector. -/
noncomputable def unweightedCoefficients {d : ℕ} (h : ℝ) (x : CoefficientL2 d) : Seq d :=
  fun n => ((Real.sqrt (h^d) : ℂ))⁻¹ * x n

theorem unweightedCoefficients_mem_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (x : CoefficientL2 d) : SeqMem h 2 (unweightedCoefficients h x) := by
  let f := unweightedCoefficients h x
  have H : Memℓp f (2 : ℝ≥0∞) := by
    have hx : Memℓp (fun n : Lattice d => x n) (2 : ℝ≥0∞) := x.property
    exact hx.const_mul ((Real.sqrt (h^d) : ℂ)⁻¹)
  have S : Summable (fun n => ‖f n‖ ^ (2 : ℕ)) := by
    simpa [Real.rpow_natCast] using H.summable (by norm_num)
  have E : (∑' n, (‖f n‖ₑ : ℝ≥0∞) ^ (2 : ℝ)) =
      ENNReal.ofReal (∑' n, ‖f n‖ ^ (2 : ℕ)) := by
    calc
      _ = ∑' n, ENNReal.ofReal (‖f n‖ ^ (2 : ℕ)) := by
        apply tsum_congr
        intro n
        rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f n))
          (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
      _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg ‖f n‖) S).symm
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  change seqNorm h 2 f < ⊤
  rw [lattice_norm_finite h f 2 (by norm_num) (by norm_num) hh]
  norm_num only [ENNReal.toReal_ofNat, E]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)

theorem weightedCoefficients_surjective_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (x : CoefficientL2 d) :
    weightedCoefficients h hh (unweightedCoefficients h x) (unweightedCoefficients_mem_candidate h hh x) = x := by
  ext n
  have hs : (Real.sqrt (h^d) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (pow_pos hh d)).ne'
  rw [weightedCoefficients_apply, unweightedCoefficients, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- Totality gives an actual inverse synthesis on the physical frequency space. -/
theorem weightedSynthesis_surjective_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (hh : 0 < h) (G : PhysicalL2 d h) :
    ∃ f : Seq d, ∃ hf : SeqMem h 2 f, weightedSynthesis k h hh f hf = G := by
  obtain ⟨x,hx⟩ := physicalSynthesis_surjective_from_density_candidate k h hh
    (physical_all_density_candidate d k h hh) G
  refine ⟨unweightedCoefficients h x, unweightedCoefficients_mem_candidate h hh x, ?_⟩
  rw [weightedSynthesis, weightedCoefficients_surjective_candidate, hx]

/-- The complete normalized basis on the actual physical frequency measure. -/
noncomputable def completePhysicalBasis {d : ℕ} (k : HilbertKernel) (h : ℝ) (hh : 0 < h) :
    HilbertBasis (Lattice d) ℂ (PhysicalL2 d h) :=
  physicalHilbertBasis k h hh (physical_all_density_candidate d k h hh)

/-- A representative of the Hilbert transform, defined as zero outside l2.
No theorem asserts a pointwise series on arbitrary l2 coefficients. -/
noncomputable def hilbertTransform {d : ℕ} (k : HilbertKernel) (h : ℝ) (hh : 0 < h)
    (f : Seq d) : Frequency d → ℂ := by
  classical
  exact if hf : SeqMem h 2 f then weightedSynthesis k h hh f hf else 0

theorem hilbertTransform_of_mem {d : ℕ} (k : HilbertKernel) (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 2 f) : hilbertTransform k h hh f = weightedSynthesis k h hh f hf := by
  simp [hilbertTransform,hf]

/-- Original independent Fourier L² target, now with a proof attempt for all clauses. -/
theorem FourierL2_candidate : Targets.FourierL2 := by
  intro d h hh
  refine ⟨hilbertTransform .fourier h hh, ?_, ?_, ?_⟩
  · intro f hf
    rw [hilbertTransform_of_mem _ _ _ _ hf]
    refine ⟨weightedSynthesis_mem_candidate _ _ _ _ _, (weightedSynthesis_norm_candidate _ _ _ _ _).symm, ?_, ?_⟩
    · simpa only [physicalPartial_fourier] using weightedSynthesis_partial_limit_candidate .fourier h hh f hf
    · rw [← physicalInverse_fourier_candidate]; exact weightedSynthesis_inverse_candidate .fourier h hh f hf
  · intro f h1 h2
    rw [hilbertTransform_of_mem _ _ _ _ h2, ← physicalSeries_fourier]
    exact weightedSynthesis_absolute_agreement_candidate .fourier h hh f h1 h2
  · intro G hG
    obtain ⟨f,hf,E⟩ := weightedSynthesis_surjective_candidate .fourier h hh (hG.toLp G)
    refine ⟨f,hf,?_⟩
    rw [hilbertTransform_of_mem _ _ _ _ hf, E]
    exact MemLp.coeFn_toLp hG

/-- Original independent two Hartley L² targets, with no added density premise. -/
theorem HartleyL2_candidate : Targets.HartleyL2 := by
  intro d h hh
  refine ⟨hilbertTransform .joint h hh, hilbertTransform .separable h hh, ?_, ?_, ?_⟩
  · intro f hf
    rw [hilbertTransform_of_mem _ _ _ _ hf, hilbertTransform_of_mem _ _ _ _ hf]
    refine ⟨weightedSynthesis_mem_candidate .joint h hh f hf, weightedSynthesis_mem_candidate .separable h hh f hf,
      weightedSynthesis_norm_candidate .joint h hh f hf, weightedSynthesis_norm_candidate .separable h hh f hf, ?_, ?_⟩
    · rw [← physicalInverse_joint_candidate]; exact weightedSynthesis_inverse_candidate .joint h hh f hf
    · rw [← physicalInverse_sep_candidate]; exact weightedSynthesis_inverse_candidate .separable h hh f hf
  · intro f h1 h2
    rw [hilbertTransform_of_mem _ _ _ _ h2, hilbertTransform_of_mem _ _ _ _ h2,
      ← physicalSeries_joint, ← physicalSeries_sep]
    exact ⟨weightedSynthesis_absolute_agreement_candidate .joint h hh f h1 h2,
      weightedSynthesis_absolute_agreement_candidate .separable h hh f h1 h2⟩
  · intro G hG
    obtain ⟨f,hf,E⟩ := weightedSynthesis_surjective_candidate .joint h hh (hG.toLp G)
    obtain ⟨g,hg,J⟩ := weightedSynthesis_surjective_candidate .separable h hh (hG.toLp G)
    refine ⟨f,g,hf,hg,?_,?_⟩
    · rw [hilbertTransform_of_mem _ _ _ _ hf,E]; exact MemLp.coeFn_toLp hG
    · rw [hilbertTransform_of_mem _ _ _ _ hg,J]; exact MemLp.coeFn_toLp hG

/-- Every frequency vector has the stated inverse, with weighted l2 membership. -/
theorem physicalInverse_mem_and_right_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (hh : 0 < h) (G : PhysicalL2 d h) :
    ∃ hf : SeqMem h 2 (physicalInverse k h G),
      weightedSynthesis k h hh (physicalInverse k h G) hf = G := by
  obtain ⟨f,hf,E⟩ := weightedSynthesis_surjective_candidate k h hh G
  have J := weightedSynthesis_inverse_candidate k h hh f hf
  rw [E] at J
  refine ⟨J.symm ▸ hf, ?_⟩
  simpa only [J] using E

/-- The Hilbert domain is represented by the scaled coefficients h^(d/2) f(n).
Thus this is a unitary linear equivalence for the weighted space, not a
mere norm-preserving map of individual functions. -/
noncomputable def completePhysicalUnitary {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (hh : 0 < h) : CoefficientL2 d ≃ₗᵢ[ℂ] PhysicalL2 d h :=
  LinearIsometryEquiv.ofSurjective (physicalSynthesis k h hh)
    (physicalSynthesis_surjective_from_density_candidate k h hh (physical_all_density_candidate d k h hh))

theorem completePhysicalUnitary_apply_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (hh : 0 < h) (x : CoefficientL2 d) :
    completePhysicalUnitary k h hh x = physicalSynthesis k h hh x := rfl

theorem completePhysicalUnitary_adjoint_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (hh : 0 < h) :
    ContinuousLinearMap.adjoint (completePhysicalUnitary (d := d) k h hh : CoefficientL2 d →L[ℂ] PhysicalL2 d h) =
      ((completePhysicalUnitary (d := d) k h hh).symm : PhysicalL2 d h →L[ℂ] CoefficientL2 d) :=
  (completePhysicalUnitary (d := d) k h hh).adjoint_eq_symm

theorem completePhysicalBasis_apply_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (hh : 0 < h) (n : Lattice d) :
    completePhysicalBasis k h hh n = physicalKernelVector k h hh n := by
  unfold completePhysicalBasis physicalHilbertBasis
  rw [HilbertBasis.coe_mk]

/-- Expose all extra basis, Parseval, agreement and inverse clauses at the
actual manuscript domains. The existing FourierL2/HartleyL2 are retained. -/
def Targets.PhysicalPlancherelAll : Prop :=
  ∀ (d : ℕ) (k : HilbertKernel) (h : ℝ) (hh : 0 < h),
    (∃ U : CoefficientL2 d ≃ₗᵢ[ℂ] PhysicalL2 d h,
      (∀ x, U x = physicalSynthesis k h hh x) ∧
      ContinuousLinearMap.adjoint (U : CoefficientL2 d →L[ℂ] PhysicalL2 d h) =
        (U.symm : PhysicalL2 d h →L[ℂ] CoefficientL2 d)) ∧
    (∃ B : HilbertBasis (Lattice d) ℂ (PhysicalL2 d h),
      ∀ n, B n = physicalKernelVector k h hh n) ∧
    (∀ f g : Seq d, ∀ hf : SeqMem h 2 f, ∀ hg : SeqMem h 2 g,
      (∫ y, weightedSynthesis k h hh f hf y *
        (starRingEnd ℂ) (weightedSynthesis k h hh g hg y) ∂freqMeasure d h) =
          (h : ℂ)^d * ∑' n, f n * (starRingEnd ℂ) (g n)) ∧
    (∀ f : Seq d, ∀ _h1 : SeqMem h 1 f, ∀ h2 : SeqMem h 2 f,
      (weightedSynthesis k h hh f h2 : Frequency d → ℂ) =ᵐ[freqMeasure d h]
        physicalSeries k h f) ∧
    (∀ G : PhysicalL2 d h, ∃ hf : SeqMem h 2 (physicalInverse k h G),
      weightedSynthesis k h hh (physicalInverse k h G) hf = G)

theorem physicalPlancherelAll_candidate : Targets.PhysicalPlancherelAll := by
  intro d k h hh
  exact ⟨⟨completePhysicalUnitary k h hh, completePhysicalUnitary_apply_candidate k h hh,
    completePhysicalUnitary_adjoint_candidate k h hh⟩,
    ⟨completePhysicalBasis k h hh, completePhysicalBasis_apply_candidate k h hh⟩,
    weightedSynthesis_parseval_candidate k h hh,
    weightedSynthesis_absolute_agreement_candidate k h hh,
    physicalInverse_mem_and_right_candidate k h hh⟩

example : Targets.FourierL2 := FourierL2_candidate
example : Targets.HartleyL2 := HartleyL2_candidate

end Hartley
