import Hartley.HilbertInversion
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology InnerProductSpace
namespace Hartley

/-- A single series definition for the three original, unnormalized kernels. -/
noncomputable def physicalSeries {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (f : Seq d) (y : Frequency d) : ℂ :=
  (h : ℂ)^d * ∑' n, f n * unitHilbertKernel k n (physicalDilation h y)

theorem physicalSeries_fourier {d : ℕ} (h : ℝ) (f : Seq d) :
    physicalSeries .fourier h f = fourier h f := by
  funext y
  unfold physicalSeries fourier
  congr 1
  apply tsum_congr
  intro n
  simp [unitHilbertKernel, phase_physical_scale, physicalDilation]

theorem physicalSeries_joint {d : ℕ} (h : ℝ) (f : Seq d) :
    physicalSeries .joint h f = jointHartley h f := by
  funext y
  unfold physicalSeries jointHartley
  congr 1
  apply tsum_congr
  intro n
  simp [unitHilbertKernel, phase_physical_scale, physicalDilation]

theorem physicalSeries_sep {d : ℕ} (h : ℝ) (f : Seq d) :
    physicalSeries .separable h f = sepHartley h f := by
  funext y
  unfold physicalSeries sepHartley
  congr 1
  apply tsum_congr
  intro n
  congr 1
  simp only [unitHilbertKernel, sepKernelOne, physicalDilation, one_mul]
  apply Finset.prod_congr rfl
  intro j hj
  congr 2 <;> ring

theorem physicalPartial_fourier {d : ℕ} (h : ℝ) (s : Finset (Lattice d)) (f : Seq d) :
    physicalPartial .fourier h s f = fourierPartial h s f := by
  funext y
  simp [physicalPartial, fourierPartial, unitHilbertKernel, phase_physical_scale, physicalDilation]

theorem physicalPartial_continuous {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (s : Finset (Lattice d)) (f : Seq d) : Continuous (physicalPartial k h s f) := by
  unfold physicalPartial
  apply continuous_const.mul
  exact continuous_finset_sum _ fun n _ => continuous_const.mul
    ((unitHilbertKernel_continuous k n).comp (physicalDilation_continuous h))

theorem physicalSeries_continuous {d : ℕ} (k : HilbertKernel) (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 1 f) : Continuous (physicalSeries k h f) := by
  cases k
  · rw [physicalSeries_fourier]; exact fourier_continuous h hh f (seqMem_one_summable h hh f hf)
  · rw [physicalSeries_joint]; exact joint_continuous h hh f hf
  · rw [physicalSeries_sep]; exact sep_continuous h hh f hf

/-- Uniform convergence of all three physical kernel series on the l1 domain. -/
theorem physicalSeries_uniform_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (hh : 0 < h) (f : Seq d) (hf : SeqMem h 1 f) :
    TendstoUniformly (fun s : Finset (Lattice d) => physicalPartial k h s f)
      (physicalSeries k h f) atTop := by
  have hs := ((seqMem_one_summable h hh f hf).mul_right (kernelBound d)).mul_left (h^d)
  have H := tendstoUniformly_tsum (f := fun n y => (h : ℂ)^d *
      (f n * unitHilbertKernel k n (physicalDilation h y))) hs (fun n y => by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, norm_mul]
        gcongr
        exact unitHilbertKernel_bound k n _)
  change TendstoUniformly
    (fun (s : Finset (Lattice d)) (y : Frequency d) =>
      (h : ℂ)^d * ∑ n ∈ s, f n * unitHilbertKernel k n (physicalDilation h y))
    (fun y => (h : ℂ)^d * ∑' n, f n * unitHilbertKernel k n (physicalDilation h y)) atTop
  simpa only [Finset.mul_sum, tsum_mul_left] using H

/-- Uniform convergence implies convergence in measure without any integrability
assumption or countable exhaustion choice. -/
theorem uniform_tendstoInMeasure_candidate {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (l : Filter ι) (F : ι → X → ℂ) (G : X → ℂ)
    (H : TendstoUniformly F G l) : TendstoInMeasure μ F l G := by
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  have E := (Metric.tendstoUniformly_iff.mp H) ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [E] with i hi
  have hz : {x | ε ≤ dist (F i x) (G x)} = ∅ := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact not_le_of_gt (by simpa [dist_comm] using hi x)
  rw [hz, measure_empty]

/-- Identify the unique limit in measure; no surjectivity/density premise. -/
theorem weightedSynthesis_absolute_agreement_candidate {d : ℕ} (k : HilbertKernel)
    (h : ℝ) (hh : 0 < h) (f : Seq d) (h1 : SeqMem h 1 f) (h2 : SeqMem h 2 f) :
    (weightedSynthesis k h hh f h2 : Frequency d → ℂ) =ᵐ[freqMeasure d h]
      physicalSeries k h f := by
  have H := tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) (by norm_num)
    (fun s => (physicalPartial_continuous k h s f).aestronglyMeasurable)
    (weightedSynthesis_mem_candidate k h hh f h2).1
    (weightedSynthesis_partial_limit_candidate k h hh f h2)
  have J := uniform_tendstoInMeasure_candidate (freqMeasure d h) atTop _ _
    (physicalSeries_uniform_candidate k h hh f h1)
  exact tendstoInMeasure_ae_unique H J

end Hartley
