import Hartley.FiniteInversion

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-- Finite expansions against a dual family with exact integral Gram matrix.
All integrations are on the genuine frequency measure. -/
theorem finite_gram_synthesis {d : ℕ} (K L : Lattice d → Frequency d → ℂ)
    (hI : ∀ m n, Integrable (fun y => K m y * L n y) (freqMeasure d 1))
    (hG : ∀ m n, (∫ y, K m y * L n y ∂freqMeasure d 1) = if m = n then 1 else 0)
    (f : FinSeq d) (n : Lattice d) :
    (∫ y, (∑ m ∈ f.support, f m * K m y) * L n y ∂freqMeasure d 1) = f n := by
  classical
  simp_rw [Finset.sum_mul, mul_assoc]
  have Hsum :
      (∫ y, ∑ m ∈ f.support, f m * (K m y * L n y) ∂freqMeasure d 1) =
      ∑ m ∈ f.support, ∫ y, f m * (K m y * L n y) ∂freqMeasure d 1 := by
    exact integral_finset_sum (s := f.support) (f := fun m y => f m * (K m y * L n y))
      (fun m _ => (hI m n).const_mul (f m))
  rw [Hsum]
  simp_rw [integral_const_mul,hG]
  by_cases hn : n ∈ f.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro m hm hne; simp [hne]
    · exact fun h => (h hn).elim
  · have hf : f n = 0 := by simpa [Finsupp.mem_support_iff] using hn
    rw [hf]
    apply Finset.sum_eq_zero
    intro m hm
    have hne : m ≠ n := fun h => hn (h ▸ hm)
    simp [hne]

/-- Finite Parseval identity for any exact Gram pair. -/
theorem finite_gram_pair {d : ℕ} (K L : Lattice d → Frequency d → ℂ)
    (hI : ∀ m n, Integrable (fun y => K m y * L n y) (freqMeasure d 1))
    (hG : ∀ m n, (∫ y, K m y * L n y ∂freqMeasure d 1) = if m = n then 1 else 0)
    (f g : FinSeq d) :
    (∫ y, (∑ m ∈ f.support, f m * K m y) *
      (∑ n ∈ g.support, (starRingEnd ℂ) (g n) * L n y) ∂freqMeasure d 1) =
      ∑ n ∈ g.support, f n * (starRingEnd ℂ) (g n) := by
  classical
  have E : (fun y : Frequency d => (∑ m ∈ f.support, f m * K m y) *
      (∑ n ∈ g.support, (starRingEnd ℂ) (g n) * L n y)) =
      fun y => ∑ n ∈ g.support, (starRingEnd ℂ) (g n) * ((∑ m ∈ f.support, f m * K m y)*L n y) := by
    funext y
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  rw [E, integral_finset_sum]
  · simp_rw [integral_const_mul, finite_gram_synthesis K L hI hG f]
    apply Finset.sum_congr rfl
    intro n hn
    exact mul_comm _ _
  · intro n hn
    simp_rw [Finset.sum_mul,mul_assoc]
    exact (integrable_finset_sum _ (fun m _ => (hI m n).const_mul (f m))).const_mul _

theorem joint_kernel_pair_integrable {d : ℕ} (m n : Lattice d) :
    Integrable (fun y => (cas (phase 1 m y) : ℂ)*(cas (phase 1 n y) : ℂ)) (freqMeasure d 1) := by
  letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  apply Integrable.of_bound (by apply Continuous.aestronglyMeasurable; unfold cas phase; fun_prop) 2
  apply Filter.Eventually.of_forall
  intro y
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ Real.sqrt 2 * Real.sqrt 2 := mul_le_mul (cas_abs_bound _) (cas_abs_bound _) (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = 2 := by rw [Real.mul_self_sqrt (by norm_num)]

/-- Genuine Hartley inversion on c00, at unit spacing. -/
theorem inverseHartley_finsupp_one {d : ℕ} (f : FinSeq d) :
    inverseHartley 1 (jointHartley 1 f) = (f : Seq d) := by
  funext n
  unfold inverseHartley
  simp_rw [joint_finsupp_partial, jointPartial, Complex.ofReal_one, one_pow, one_mul]
  exact finite_gram_synthesis (fun m y => (cas (phase 1 m y) : ℂ))
    (fun n y => (cas (phase 1 n y) : ℂ)) joint_kernel_pair_integrable hartley_character_pair_one f n

/-- Parseval for both finite-support inputs on the true unit box. -/
theorem joint_parseval_finsupp_one {d : ℕ} (f g : FinSeq d) :
    (∫ y, jointHartley 1 f y * (starRingEnd ℂ) (jointHartley 1 g y) ∂freqMeasure d 1) =
      ∑ n ∈ g.support, f n * (starRingEnd ℂ) (g n) := by
  classical
  simp_rw [joint_finsupp_partial,jointPartial, Complex.ofReal_one, one_pow, one_mul,
    map_sum, map_mul, Complex.conj_ofReal]
  exact finite_gram_pair (fun m y => (cas (phase 1 m y) : ℂ))
    (fun n y => (cas (phase 1 n y) : ℂ)) joint_kernel_pair_integrable hartley_character_pair_one f g

theorem fourier_kernel_pair_integrable {d : ℕ} (m n : Lattice d) :
    Integrable (fun y => fourierKernel (phase 1 m y)*fourierKernel (-(phase 1 n y))) (freqMeasure d 1) := by
  letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  apply Integrable.of_bound (by apply Continuous.aestronglyMeasurable; unfold fourierKernel phase; fun_prop) 1
  exact Filter.Eventually.of_forall (fun y => by simp [fourierKernel_norm])

theorem fourier_kernel_conjugate (x : ℝ) : (starRingEnd ℂ) (fourierKernel x) = fourierKernel (-x) := by
  unfold fourierKernel
  rw [← Complex.exp_conj]
  congr 1
  simp

theorem fourier_parseval_finsupp_one {d : ℕ} (f g : FinSeq d) :
    (∫ y, fourier 1 f y * (starRingEnd ℂ) (fourier 1 g y) ∂freqMeasure d 1) =
      ∑ n ∈ g.support, f n * (starRingEnd ℂ) (g n) := by
  classical
  simp_rw [fourier_finsupp_partial,fourierPartial, Complex.ofReal_one, one_pow, one_mul,
    map_sum, map_mul, fourier_kernel_conjugate]
  exact finite_gram_pair (fun m y => fourierKernel (phase 1 m y))
    (fun n y => fourierKernel (-(phase 1 n y))) fourier_kernel_pair_integrable freq_character_pair_one f g

/-- Change of variables for the actual physical frequency integral. -/
theorem integral_physical_dilation {d : ℕ} (h : ℝ) (hh : 0 < h) (G : Frequency d → ℂ)
    (hG : Continuous G) :
    (∫ y, G (physicalDilation h y) ∂freqMeasure d h) = ((h^d)⁻¹ : ℝ) • ∫ y, G y ∂freqMeasure d 1 := by
  rw [← integral_map (physicalDilation_continuous (d := d) h).aemeasurable hG.aestronglyMeasurable,
    freqMeasure_dilation h hh, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

/-- Full physical normalization of the finite-support Fourier inverse. -/
theorem inverseFourier_finsupp_weighted {d : ℕ} (h : ℝ) (hh : 0 < h) (f : FinSeq d) :
    inverseFourier h (fourier h f) = (f : Seq d) := by
  funext n
  unfold inverseFourier
  simp_rw [fourier_physical_scale h, phase_physical_scale h, mul_assoc]
  rw [integral_const_mul]
  have Hscale := integral_physical_dilation h hh
    (fun y : Frequency d => fourier 1 f y * fourierKernel (-(phase 1 n y))) (by
    exact (fourier_continuous 1 (by norm_num) _ (seqMem_one_summable 1 (by norm_num) _
      (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero f))).mul
      (fourierKernel_continuous.comp (phase_continuous 1 n).neg))
  have H := congrFun (inverseFourier_finsupp_one f) n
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

/-- Full physical normalization of the finite-support joint Hartley inverse. -/
theorem inverseHartley_finsupp_weighted {d : ℕ} (h : ℝ) (hh : 0 < h) (f : FinSeq d) :
    inverseHartley h (jointHartley h f) = (f : Seq d) := by
  funext n
  unfold inverseHartley
  simp_rw [joint_physical_scale h, phase_physical_scale h, mul_assoc]
  rw [integral_const_mul]
  have Hscale := integral_physical_dilation h hh
    (fun y : Frequency d => jointHartley 1 f y * (cas (phase 1 n y) : ℂ)) (by
    apply (joint_continuous 1 (by norm_num) _ (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero f)).mul
    unfold cas phase
    fun_prop)
  have H := congrFun (inverseHartley_finsupp_one f) n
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

end Hartley
