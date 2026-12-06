import Hartley.WeightedHilbertSynthesis

open MeasureTheory Filter
open scoped ENNReal BigOperators InnerProductSpace Topology
namespace Hartley

/-- The coefficient functional is continuous on L². Its value on the
orthogonal synthesis is the original coefficient, even before totality. -/
theorem physicalSynthesis_coefficient_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (hh : 0 < h) (x : CoefficientL2 d) (n : Lattice d) :
    inner ℂ (physicalKernelVector k h hh n) (physicalSynthesis k h hh x) = x n := by
  classical
  have H := (physicalSynthesis_hasSum_candidate k h hh x).mapL
    (innerSL ℂ (physicalKernelVector k h hh n))
  have ho := (orthonormal_iff_ite.mp (physical_orthonormal_candidate (d := d) k h hh))
  simp only [innerSL_apply, inner_smul_right, ho] at H
  have E : (fun m : Lattice d => x m * (if n = m then (1 : ℂ) else 0)) =
      fun m => if m = n then x n else 0 := by
    funext m
    by_cases hm : m = n
    · subst m; simp
    · simp [hm, Ne.symm hm]
  rw [E] at H
  simpa using H.tsum_eq.symm

/-- The inverse coefficient integral is the unnormalized version of the
Hilbert coefficient functional. No surjectivity assumption is used. -/
theorem physicalCoefficient_integral_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (hh : 0 < h) (G : PhysicalL2 d h) (n : Lattice d) :
    inner ℂ (physicalKernelVector k h hh n) G = (Real.sqrt (h^d) : ℂ) *
      ∫ y, G y * (starRingEnd ℂ) (unitHilbertKernel k n (physicalDilation h y))
        ∂freqMeasure d h := by
  rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [physicalKernelVector_ae k h hh n] with y hy
  rw [hy]
  simp [normalizedPhysicalKernel, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

noncomputable def physicalInverse {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (G : Frequency d → ℂ) : Seq d := fun n =>
  ∫ y, G y * (starRingEnd ℂ) (unitHilbertKernel k n (physicalDilation h y)) ∂freqMeasure d h

theorem physicalInverse_fourier_candidate {d : ℕ} (h : ℝ) (G : Frequency d → ℂ) :
    physicalInverse HilbertKernel.fourier h G = inverseFourier h G := by
  funext n
  simp [physicalInverse, inverseFourier, unitHilbertKernel, fourier_kernel_conjugate,
    phase_physical_scale, physicalDilation]

theorem physicalInverse_joint_candidate {d : ℕ} (h : ℝ) (G : Frequency d → ℂ) :
    physicalInverse HilbertKernel.joint h G = inverseHartley h G := by
  funext n
  simp [physicalInverse, inverseHartley, unitHilbertKernel, phase_physical_scale, physicalDilation]

theorem physicalInverse_sep_candidate {d : ℕ} (h : ℝ) (G : Frequency d → ℂ) :
    physicalInverse HilbertKernel.separable h G = inverseSep h G := by
  funext n
  unfold physicalInverse inverseSep
  congr 1
  funext y
  change G y * (starRingEnd ℂ) (sepKernelOne n (physicalDilation h y)) = _
  rw [sep_kernel_real]
  unfold sepKernelOne physicalDilation
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  congr 2 <;> ring

theorem weightedSynthesis_inverse_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (hh : 0 < h) (f : Seq d) (hf : SeqMem h 2 f) :
    physicalInverse k h (weightedSynthesis k h hh f hf) = f := by
  funext n
  have H := physicalSynthesis_coefficient_candidate k h hh (weightedCoefficients h hh f hf) n
  rw [← weightedSynthesis, physicalCoefficient_integral_candidate, weightedCoefficients_apply] at H
  have hs : (Real.sqrt (h^d) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (pow_pos hh d)).ne'
  exact mul_left_cancel₀ hs H

/-- Parseval in the paper's convention (linear in the first argument).
Mathlib's complex inner product is conjugate-linear in its first argument,
so the two synthesis arguments are exchanged. -/
theorem weightedSynthesis_parseval_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (hh : 0 < h) (f g : Seq d) (hf : SeqMem h 2 f) (hg : SeqMem h 2 g) :
    (∫ y, weightedSynthesis k h hh f hf y *
      (starRingEnd ℂ) (weightedSynthesis k h hh g hg y) ∂freqMeasure d h) =
      (h : ℂ)^d * ∑' n, f n * (starRingEnd ℂ) (g n) := by
  calc
    _ = inner ℂ (weightedSynthesis k h hh g hg) (weightedSynthesis k h hh f hf) := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by simp [RCLike.inner_apply]
    _ = ∑' n, (starRingEnd ℂ) (weightedCoefficients h hh g hg n) *
      weightedCoefficients h hh f hf n := physicalSynthesis_parseval_candidate k h hh _ _
    _ = _ := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      simp only [weightedCoefficients_apply, map_mul, Complex.conj_ofReal]
      have hs : (Real.sqrt (h^d) : ℂ) * (Real.sqrt (h^d) : ℂ) = (h : ℂ)^d := by
        exact_mod_cast Real.mul_self_sqrt (pow_nonneg hh.le d)
      rw [← hs]
      ring

/-- Full square-summable sequence-domain isometry, partial sums, and inverse
clauses, for all three kernels. Agreement on l¹ and totality are separate. -/
def Targets.PhysicalSynthesisCore : Prop :=
  ∀ (d : ℕ) (k : HilbertKernel) (h : ℝ), 0 < h → ∀ (f : Seq d), SeqMem h 2 f →
    ∃ G : PhysicalL2 d h, freqNorm h 2 G = seqNorm h 2 f ∧
      Tendsto (fun s : Finset (Lattice d) => freqNorm h 2 (physicalPartial k h s f - (G : Frequency d → ℂ)))
        atTop (𝓝 0) ∧ physicalInverse k h G = f

theorem physicalSynthesisCore_candidate : Targets.PhysicalSynthesisCore := by
  intro d k h hh f hf
  exact ⟨weightedSynthesis k h hh f hf, weightedSynthesis_norm_candidate k h hh f hf,
    weightedSynthesis_partial_limit_candidate k h hh f hf, weightedSynthesis_inverse_candidate k h hh f hf⟩

end Hartley
