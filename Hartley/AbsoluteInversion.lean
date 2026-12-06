import Hartley.TensorReflectionSharp
import Hartley.PhysicalFiniteGram
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter
open scoped BigOperators ENNReal
namespace Hartley

/-- The normalized unit-box Gram relation extends from finite synthesis to
all absolutely summable coefficients by dominated termwise integration. -/
theorem absolute_gram_synthesis_candidate {d : ℕ} (K L : Lattice d → Frequency d → ℂ)
    (M : ℝ) (_hM : 0 ≤ M) (hc : ∀ m n, Continuous (fun y => K m y * L n y))
    (hb : ∀ m n y, ‖K m y * L n y‖ ≤ M)
    (hG : ∀ m n, (∫ y, K m y * L n y ∂freqMeasure d 1) = if m = n then 1 else 0)
    (f : Seq d) (hf : Summable (fun m => ‖f m‖)) (n : Lattice d) :
    (∫ y, (∑' m, f m * K m y) * L n y ∂freqMeasure d 1) = f n := by
  classical
  letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  let F : Lattice d → Frequency d → ℂ := fun m y => f m * (K m y * L n y)
  have hFi (m : Lattice d) : Integrable (F m) (freqMeasure d 1) := by
    apply Integrable.of_bound (continuous_const.mul (hc m n)).aestronglyMeasurable (‖f m‖*M)
    exact Eventually.of_forall (fun y => by
      change ‖f m * (K m y * L n y)‖ ≤ ‖f m‖ * M
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb m n y) (norm_nonneg _))
  have hFs : Summable (fun m => ∫ y, ‖F m y‖ ∂freqMeasure d 1) := by
    apply Summable.of_nonneg_of_le (fun m => integral_nonneg (fun _ => norm_nonneg _)) _ (hf.mul_right M)
    intro m
    calc
      _ ≤ ∫ _y : Frequency d, ‖f m‖*M ∂freqMeasure d 1 := by
        apply integral_mono (hFi m).norm (integrable_const _)
        intro y
        change ‖f m * (K m y * L n y)‖ ≤ ‖f m‖ * M
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hb m n y) (norm_nonneg _)
      _ = _ := by simp [integral_const,Measure.real,freqMeasure_mass_one]
  have E : (fun y => (∑' m, f m * K m y) * L n y) = fun y => ∑' m, F m y := by
    funext y
    rw [← tsum_mul_right]
    simp only [F,mul_assoc]
  rw [E, ← integral_tsum_of_summable_integral_norm hFi hFs]
  simp only [F,integral_const_mul,hG,mul_ite,mul_one,mul_zero]
  rw [tsum_eq_single n]
  · simp
  · intro m hm; simp [hm]

theorem inverseFourier_absolute_one_candidate {d : ℕ} (f : Seq d)
    (hf : SeqMem 1 1 f) : inverseFourier 1 (fourier 1 f) = f := by
  funext n
  unfold inverseFourier fourier
  simp only [Complex.ofReal_one,one_pow,one_mul]
  exact absolute_gram_synthesis_candidate
    (fun m y => fourierKernel (phase 1 m y)) (fun n y => fourierKernel (-(phase 1 n y))) 1 (by norm_num)
    (fun m n => (fourierKernel_continuous.comp (phase_continuous 1 m)).mul (fourierKernel_continuous.comp (phase_continuous 1 n).neg))
    (fun m n y => by simp [fourierKernel_norm]) freq_character_pair_one f
    (seqMem_one_summable 1 (by norm_num) f hf) n

theorem inverseHartley_absolute_one_candidate {d : ℕ} (f : Seq d)
    (hf : SeqMem 1 1 f) : inverseHartley 1 (jointHartley 1 f) = f := by
  funext n
  unfold inverseHartley jointHartley
  simp only [Complex.ofReal_one,one_pow,one_mul]
  apply absolute_gram_synthesis_candidate _ _ 2 (by norm_num) (fun m n => by unfold cas phase; fun_prop) _ hartley_character_pair_one f (seqMem_one_summable 1 (by norm_num) f hf) n
  intro m n y
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  calc
    _ ≤ Real.sqrt 2 * Real.sqrt 2 := mul_le_mul (cas_abs_bound _) (cas_abs_bound _) (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = 2 := Real.mul_self_sqrt (by norm_num)

theorem inverseSep_absolute_one_candidate {d : ℕ} (f : Seq d)
    (hf : SeqMem 1 1 f) : inverseSep 1 (sepHartley 1 f) = f := by
  funext n
  unfold inverseSep sepHartley
  simp only [Complex.ofReal_one,one_pow,one_mul]
  change (∫ y, (∑' m, f m * sepKernelOne m y) * sepKernelOne n y ∂freqMeasure d 1) = f n
  apply absolute_gram_synthesis_candidate sepKernelOne sepKernelOne ((Real.sqrt 2)^d * (Real.sqrt 2)^d) (by positivity)
    (fun m n => by unfold sepKernelOne cas; fun_prop) _ sep_kernel_pair_one f (seqMem_one_summable 1 (by norm_num) f hf) n
  intro m n y
  rw [norm_mul]
  exact mul_le_mul (by simpa [sepKernelOne] using sep_kernel_norm_bound 1 m y)
    (by simpa [sepKernelOne] using sep_kernel_norm_bound 1 n y) (norm_nonneg _) (by positivity)

/-- Physical scaling preserves absolute summability. -/
theorem absolute_unit_mem_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) : SeqMem 1 1 f := by
  exact summable_seqMem_one 1 (by norm_num) f (seqMem_one_summable h hh f hf)

/-- Inversion for every absolutely summable input, as required in the
Fourier Banach-algebra proposition. -/
theorem inverseFourier_absolute_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) : inverseFourier h (fourier h f) = f := by
  have hf1 := absolute_unit_mem_candidate h hh f hf
  funext n
  unfold inverseFourier
  simp_rw [fourier_physical_scale h,phase_physical_scale h,mul_assoc]
  rw [integral_const_mul]
  have Hscale := integral_physical_dilation h hh
    (fun y : Frequency d => fourier 1 f y * fourierKernel (-(phase 1 n y))) (by
    exact (fourier_continuous 1 (by norm_num) _ (seqMem_one_summable 1 (by norm_num) _ hf1)).mul
      (fourierKernel_continuous.comp (phase_continuous 1 n).neg))
  have H := congrFun (inverseFourier_absolute_one_candidate f hf1) n
  change (∫ y, fourier 1 f y * fourierKernel (-(phase 1 n y)) ∂freqMeasure d 1) = f n at H
  calc
    _ = (h : ℂ)^d * (((h^d)⁻¹ : ℝ) •
        (∫ y, fourier 1 f y * fourierKernel (-(phase 1 n y)) ∂freqMeasure d 1)) := by
      simpa only [physicalDilation] using
        (congrArg (fun z : ℂ => (h : ℂ)^d * z) Hscale)
    _ = f n := by
      have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      rw [H, Complex.real_smul]
      push_cast
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hhC), one_mul]

theorem inverseHartley_absolute_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) : inverseHartley h (jointHartley h f) = f := by
  have hf1 := absolute_unit_mem_candidate h hh f hf
  funext n
  unfold inverseHartley
  simp_rw [joint_physical_scale h,phase_physical_scale h,mul_assoc]
  rw [integral_const_mul]
  have Hscale := integral_physical_dilation h hh
    (fun y : Frequency d => jointHartley 1 f y * (cas (phase 1 n y) : ℂ)) (by
    apply (joint_continuous 1 (by norm_num) _ hf1).mul
    unfold cas phase; fun_prop)
  have H := congrFun (inverseHartley_absolute_one_candidate f hf1) n
  change (∫ y, jointHartley 1 f y * (cas (phase 1 n y) : ℂ) ∂freqMeasure d 1) = f n at H
  calc
    _ = (h : ℂ)^d * (((h^d)⁻¹ : ℝ) •
        (∫ y, jointHartley 1 f y * (cas (phase 1 n y) : ℂ) ∂freqMeasure d 1)) := by
      simpa only [physicalDilation] using
        (congrArg (fun z : ℂ => (h : ℂ)^d * z) Hscale)
    _ = f n := by
      have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      rw [H, Complex.real_smul]
      push_cast
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hhC), one_mul]

theorem inverseSep_absolute_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) : inverseSep h (sepHartley h f) = f := by
  have hf1 := absolute_unit_mem_candidate h hh f hf
  funext n
  unfold inverseSep
  have E (y : Frequency d) : (∏ j, (cas (h*(n j : ℝ)*y j) : ℂ)) = sepKernelOne n (physicalDilation h y) := by
    unfold sepKernelOne physicalDilation
    apply Finset.prod_congr rfl
    intro j hj; congr 2; ring
  simp_rw [sep_physical_scale h,E,mul_assoc]
  rw [integral_const_mul]
  have Hscale := integral_physical_dilation h hh
    (fun y : Frequency d => sepHartley 1 f y * sepKernelOne n y) (by
    apply (sep_continuous 1 (by norm_num) _ hf1).mul
    unfold sepKernelOne cas; fun_prop)
  have H : (∫ y, sepHartley 1 f y * sepKernelOne n y ∂freqMeasure d 1) = f n := by
    simpa only [inverseSep, sepKernelOne, one_mul] using
      (congrFun (inverseSep_absolute_one_candidate f hf1) n)
  calc
    _ = (h : ℂ)^d * (((h^d)⁻¹ : ℝ) •
        (∫ y, sepHartley 1 f y * sepKernelOne n y ∂freqMeasure d 1)) := by
      simpa only [physicalDilation] using
        (congrArg (fun z : ℂ => (h : ℂ)^d * z) Hscale)
    _ = f n := by
      have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      rw [H, Complex.real_smul]
      push_cast
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hhC), one_mul]

/-- Injectivity on the actual weighted l1 domain, rather than merely on
finitely supported sequences. -/
theorem fourier_absolute_injective_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) (H : fourier h f = fourier h g) : f = g := by
  rw [← inverseFourier_absolute_candidate h hh f hf, H,inverseFourier_absolute_candidate h hh g hg]

theorem joint_absolute_injective_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) (H : jointHartley h f = jointHartley h g) : f = g := by
  rw [← inverseHartley_absolute_candidate h hh f hf,H,inverseHartley_absolute_candidate h hh g hg]

theorem sep_absolute_injective_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) (H : sepHartley h f = sepHartley h g) : f = g := by
  rw [← inverseSep_absolute_candidate h hh f hf,H,inverseSep_absolute_candidate h hh g hg]

end Hartley
