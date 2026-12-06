import Hartley.AbsoluteInversion
import Hartley.TorusBasis
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space

open MeasureTheory Filter
open scoped ENNReal BigOperators InnerProductSpace Topology
namespace Hartley

/-- Each kernel is kept distinct; the Hilbert construction uses the real frequency box. -/
inductive HilbertKernel where
  | fourier | joint | separable
  deriving DecidableEq

noncomputable def unitHilbertKernel {d : ℕ} (k : HilbertKernel) (n : Lattice d)
    (y : Frequency d) : ℂ :=
  match k with
  | .fourier => fourierKernel (phase 1 n y)
  | .joint => (cas (phase 1 n y) : ℂ)
  | .separable => sepKernelOne n y

noncomputable def kernelBound (d : ℕ) : ℝ := max 1 (max (Real.sqrt 2) ((Real.sqrt 2)^d))

theorem unitHilbertKernel_continuous {d : ℕ} (k : HilbertKernel) (n : Lattice d) :
    Continuous (unitHilbertKernel k n) := by
  cases k <;> unfold unitHilbertKernel
  · exact fourierKernel_continuous.comp (phase_continuous 1 n)
  · unfold cas phase; fun_prop
  · unfold sepKernelOne cas phase; fun_prop

theorem unitHilbertKernel_bound {d : ℕ} (k : HilbertKernel) (n : Lattice d) (y : Frequency d) :
    ‖unitHilbertKernel k n y‖ ≤ kernelBound d := by
  cases k <;> simp only [unitHilbertKernel, kernelBound]
  · rw [fourierKernel_norm]; exact le_max_left _ _
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact (cas_abs_bound _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (by simpa [sepKernelOne] using sep_kernel_norm_bound 1 n y :
      ‖sepKernelOne n y‖ ≤ (Real.sqrt 2)^d).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem unitHilbertKernel_gram {d : ℕ} (k : HilbertKernel) (m n : Lattice d) :
    (∫ y, (starRingEnd ℂ) (unitHilbertKernel k m y) * unitHilbertKernel k n y
       ∂freqMeasure d 1) = if m = n then 1 else 0 := by
  cases k
  · simp only [unitHilbertKernel, fourier_kernel_conjugate]
    simpa [mul_comm, eq_comm] using freq_character_pair_one n m
  · simp only [unitHilbertKernel, Complex.conj_ofReal]
    exact hartley_character_pair_one m n
  · simp only [unitHilbertKernel, sep_kernel_real]
    exact sep_kernel_pair_one m n

/-- Physical mass h^{-d}, obtained from the already developed dilation formula. -/
theorem physical_frequency_mass_candidate (d : ℕ) (h : ℝ) (hh : 0 < h) :
    freqMeasure d h Set.univ = ENNReal.ofReal ((h^d)⁻¹) := by
  have E := congrArg (fun μ : Measure (Frequency d) => μ Set.univ)
    (freqMeasure_dilation (d := d) h hh)
  simpa [Measure.map_apply (physicalDilation_continuous (d := d) h).measurable
    MeasurableSet.univ, freqMeasure_mass_one] using E

noncomputable abbrev PhysicalL2 (d : ℕ) (h : ℝ) := Lp ℂ 2 (freqMeasure d h)
abbrev CoefficientL2 (d : ℕ) := lp (fun _ : Lattice d => ℂ) 2

/-- h^{d/2} times the physical kernel: this, not h^d times the kernel,
is the normalized orthonormal family. -/
noncomputable def normalizedPhysicalKernel {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (n : Lattice d) (y : Frequency d) : ℂ :=
  (Real.sqrt (h^d) : ℂ) * unitHilbertKernel k n (physicalDilation h y)

theorem normalizedPhysicalKernel_mem_candidate {d : ℕ} (k : HilbertKernel)
    (h : ℝ) (hh : 0 < h) (n : Lattice d) :
    MemLp (normalizedPhysicalKernel k h n) 2 (freqMeasure d h) := by
  letI : IsFiniteMeasure (freqMeasure d h) :=
    ⟨by rw [physical_frequency_mass_candidate d h hh]; exact ENNReal.ofReal_lt_top⟩
  apply MemLp.of_bound (C := Real.sqrt (h^d) * kernelBound d)
  · exact (continuous_const.mul ((unitHilbertKernel_continuous k n).comp
      (physicalDilation_continuous h))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => by
      rw [normalizedPhysicalKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (unitHilbertKernel_bound k n _) (Real.sqrt_nonneg _)

noncomputable def physicalKernelVector {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (hh : 0 < h) (n : Lattice d) : PhysicalL2 d h :=
  (normalizedPhysicalKernel_mem_candidate k h hh n).toLp _

theorem physicalKernelVector_ae {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (hh : 0 < h) (n : Lattice d) :
    physicalKernelVector k h hh n =ᵐ[freqMeasure d h] normalizedPhysicalKernel k h n :=
  MemLp.coeFn_toLp _

theorem normalizedPhysicalKernel_gram_candidate {d : ℕ} (k : HilbertKernel)
    (h : ℝ) (hh : 0 < h) (m n : Lattice d) :
    (∫ y, (starRingEnd ℂ) (normalizedPhysicalKernel k h m y) *
      normalizedPhysicalKernel k h n y ∂freqMeasure d h) = if m = n then 1 else 0 := by
  have E : (fun y => (starRingEnd ℂ) (normalizedPhysicalKernel k h m y) *
      normalizedPhysicalKernel k h n y) = fun y => (h : ℂ)^d *
      ((starRingEnd ℂ) (unitHilbertKernel k m (physicalDilation h y)) *
        unitHilbertKernel k n (physicalDilation h y)) := by
    funext y
    simp only [normalizedPhysicalKernel, map_mul, Complex.conj_ofReal]
    have hs : (Real.sqrt (h^d) : ℂ) * (Real.sqrt (h^d) : ℂ) = (h : ℂ)^d := by
      exact_mod_cast Real.mul_self_sqrt (pow_nonneg hh.le d)
    rw [← hs]; ring
  let G : Frequency d → ℂ := fun y =>
    (starRingEnd ℂ) (unitHilbertKernel k m y) * unitHilbertKernel k n y
  have hG : Continuous G :=
    (Complex.continuous_conj.comp (unitHilbertKernel_continuous k m)).mul
      (unitHilbertKernel_continuous k n)
  rw [E, integral_const_mul]
  change (h : ℂ)^d * (∫ y, G (physicalDilation h y) ∂freqMeasure d h) = _
  rw [integral_physical_dilation h hh G hG]
  change (h : ℂ)^d * (((h^d)⁻¹ : ℝ) •
    (∫ y, (starRingEnd ℂ) (unitHilbertKernel k m y) * unitHilbertKernel k n y
      ∂freqMeasure d 1)) = _
  rw [unitHilbertKernel_gram k m n, Complex.real_smul]
  by_cases H : m = n
  · simp [H]
    push_cast
    field_simp [hh.ne']
  · simp [H]

theorem physical_orthonormal_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (hh : 0 < h) : Orthonormal ℂ (physicalKernelVector (d := d) k h hh) := by
  classical
  rw [orthonormal_iff_ite]
  intro m n
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ y, (starRingEnd ℂ) (normalizedPhysicalKernel k h m y) *
      normalizedPhysicalKernel k h n y ∂freqMeasure d h := by
      apply integral_congr_ae
      filter_upwards [physicalKernelVector_ae k h hh m, physicalKernelVector_ae k h hh n] with y hm hn
      rw [hm, hn]
      simp [RCLike.inner_apply, mul_comm]
    _ = _ := normalizedPhysicalKernel_gram_candidate k h hh m n

/-- No density premise is needed for the isometric embedding into L². -/
noncomputable def physicalSynthesis {d : ℕ} (k : HilbertKernel) (h : ℝ) (hh : 0 < h) :
    CoefficientL2 d →ₗᵢ[ℂ] PhysicalL2 d h :=
  (physical_orthonormal_candidate (d := d) k h hh).orthogonalFamily.linearIsometry

theorem physicalSynthesis_hasSum_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (hh : 0 < h) (x : CoefficientL2 d) :
    HasSum (fun n => x n • physicalKernelVector k h hh n) (physicalSynthesis k h hh x) := by
  simpa [physicalSynthesis, LinearIsometry.toSpanSingleton_apply] using
    (physical_orthonormal_candidate (d := d) k h hh).orthogonalFamily.hasSum_linearIsometry x

theorem physicalSynthesis_norm_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (hh : 0 < h) (x : CoefficientL2 d) : ‖physicalSynthesis k h hh x‖ = ‖x‖ :=
  (physicalSynthesis k h hh).norm_map x

theorem physicalSynthesis_parseval_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (hh : 0 < h) (x z : CoefficientL2 d) :
    inner ℂ (physicalSynthesis k h hh x) (physicalSynthesis k h hh z) =
      ∑' n, (starRingEnd ℂ) (x n) * z n := by
  rw [(physicalSynthesis k h hh).inner_map_map, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  simp only [RCLike.inner_apply, mul_comm]

/-- The density requirement is deliberately explicit: no new completeness axiom. -/
noncomputable def physicalHilbertBasis {d : ℕ} (k : HilbertKernel) (h : ℝ) (hh : 0 < h)
    (hdense : ⊤ ≤ (Submodule.span ℂ (Set.range (physicalKernelVector (d := d) k h hh))).topologicalClosure) :
    HilbertBasis (Lattice d) ℂ (PhysicalL2 d h) :=
  HilbertBasis.mk (physical_orthonormal_candidate k h hh) hdense

theorem physicalSynthesis_surjective_from_density_candidate {d : ℕ} (k : HilbertKernel)
    (h : ℝ) (hh : 0 < h)
    (hdense : ⊤ ≤ (Submodule.span ℂ (Set.range (physicalKernelVector (d := d) k h hh))).topologicalClosure) :
    Function.Surjective (physicalSynthesis (d := d) k h hh) := by
  exact ((physical_orthonormal_candidate (d := d) k h hh).isHilbertSum hdense).surjective_isometry

end Hartley
