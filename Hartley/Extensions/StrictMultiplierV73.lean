import Hartley.Extensions.NonattainmentV58
import Hartley.Extensions.HartleyMultiplierFull
import Hartley.Extensions.YoungInterpolationComplete
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Hartley

/-- A nonconstant lattice phase has null level sets. The proof is on the
ambient real frequency space, so it remains valid on the physical box. -/
theorem phase_level_null_v73_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (n : Lattice d) (hn : n ≠ 0) (c : ℝ) :
    volume {y : Frequency d | phase h n y = c} = 0 := by
  classical
  let L : Frequency d →ₗ[ℝ] ℝ := h • ∑ j : Fin d, (n j : ℝ) • LinearMap.proj j
  have hL (y : Frequency d) : L y = phase h n y := by
    simp [L,phase,Finset.sum_apply,smul_eq_mul]
  let S := AffineSubspace.comap L.toAffineMap (affineSpan ℝ ({c} : Set ℝ))
  have hS (y : Frequency d) : y ∈ S ↔ phase h n y = c := by
    change L y ∈ affineSpan ℝ ({c} : Set ℝ) ↔ _
    rw [hL]
    exact AffineSubspace.mem_affineSpan_singleton ℝ ℝ
  have hs : S ≠ ⊤ := by
    intro E
    have hz : phase h n 0 = c := (hS 0).mp (by rw [E]; trivial)
    have hc : c = 0 := by simpa [phase] using hz.symm
    apply hn
    funext j
    let y : Frequency d := fun k => if k = j then 1 else 0
    have hy : phase h n y = c := (hS y).mp (by rw [E]; trivial)
    have hy' : phase h n y = h * (n j : ℝ) := by
      simp [phase,y,Finset.sum_ite_eq',mul_ite]
    rw [hy',hc,mul_eq_zero] at hy
    exact_mod_cast hy.resolve_left hh.ne'
  have E : (S : Set (Frequency d)) = {y | phase h n y = c} := Set.ext hS
  rw [← E]
  exact Measure.addHaar_affineSubspace (volume : Measure (Frequency d)) S hs

/-- Saturating the joint kernel requires one of countably many null phase
levels. The zero lattice point never saturates. -/
theorem phase_ae_nonsaturation_v73_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (n : Lattice d) : ∀ᵐ y ∂freqMeasure d h,
      Real.cos (phase h n y) ≠ Real.sin (phase h n y) := by
  by_cases hn : n = 0
  · subst n; exact Eventually.of_forall (fun y => by simp [phase])
  have H (k : ℤ) : ∀ᵐ y ∂freqMeasure d h,
      phase h n y ≠ (k : ℝ)*Real.pi + Real.pi/4 := by
    rw [ae_iff]
    simp only [not_not]
    have E := phase_level_null_v73_candidate h hh n hn ((k:ℝ)*Real.pi+Real.pi/4)
    unfold freqMeasure
    rw [Measure.smul_apply,Measure.restrict_apply]
    · rw [measure_mono_null Set.inter_subset_left E,smul_eq_mul,mul_zero]
    · exact (isClosed_singleton.preimage (phase_continuous h n)).measurableSet
  filter_upwards [ae_all_iff.mpr H] with y hy
  intro he
  have hs : Real.sin (phase h n y - Real.pi/4) = 0 := by
    rw [Real.sin_sub,Real.sin_pi_div_four,Real.cos_pi_div_four,he]; ring
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hs
  exact hy k (by linarith [hk])

/-- Finite nonzero Hartley data lose the sqrt(2) pointwise bound a.e. -/
theorem joint_finite_ae_strict_v73_candidate {d : ℕ} (f : FinSeq d) (hf : f ≠ 0) :
    ∀ᵐ y ∂freqMeasure d 1,
      ‖jointHartley 1 f y‖ < Real.sqrt 2 * ∑ m ∈ f.support, ‖f m‖ := by
  have hs : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf
  obtain ⟨n,hn⟩ := hs
  filter_upwards [phase_ae_nonsaturation_v73_candidate 1 (by norm_num) n] with y hy
  exact joint_finite_strict_v58_candidate f y n hn hy

/-- Strict comparison of two bounded continuous L2 functions, including the
case where the larger function vanishes on part of the domain. -/
theorem strict_l2_comparison_v73_candidate {d : ℕ} (F G : Frequency d → ℂ)
    (hF : Continuous F) (hG : Continuous G) (M : ℝ) (hM : 0 ≤ M)
    (bF : ∀ y, ‖F y‖ ≤ M) (bG : ∀ y, ‖G y‖ ≤ M)
    (hle : ∀ y, ‖F y‖ ≤ ‖G y‖)
    (hlt : ∀ᵐ y ∂freqMeasure d 1, G y ≠ 0 → ‖F y‖ < ‖G y‖)
    (hg : freqNorm 1 2 G ≠ 0) : freqNorm 1 2 F < freqNorm 1 2 G := by
  letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  let U := fun y => ‖F y‖^2
  let V := fun y => ‖G y‖^2
  have iU : Integrable U (freqMeasure d 1) := by
    apply Integrable.of_bound (hF.norm.pow 2).aestronglyMeasurable (M^2)
    exact Eventually.of_forall (fun y => by dsimp [U]; rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [bF y,norm_nonneg (F y)])
  have iV : Integrable V (freqMeasure d 1) := by
    apply Integrable.of_bound (hG.norm.pow 2).aestronglyMeasurable (M^2)
    exact Eventually.of_forall (fun y => by dsimp [V]; rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [bG y,norm_nonneg (G y)])
  let D := fun y => V y-U y
  have hd (y : Frequency d) : 0 ≤ D y := by dsimp [D,U,V]; nlinarith [hle y,norm_nonneg (F y),norm_nonneg (G y)]
  have hs : freqMeasure d 1 (Function.support D) ≠ 0 := by
    intro hz
    have hzero : ∀ᵐ y ∂freqMeasure d 1, D y = 0 := by
      rw [ae_iff]; exact hz
    have hGzero : G =ᵐ[freqMeasure d 1] (0 : Frequency d → ℂ) := by
      filter_upwards [hzero,hlt] with y hy hstrict
      by_contra H
      have hn := hstrict H
      dsimp [D,U,V] at hy
      nlinarith [norm_nonneg (F y),norm_pos_iff.mpr H]
    apply hg
    rw [freqNorm,eLpNorm_congr_ae hGzero,eLpNorm_zero]
  have hi : 0 < ∫ y, D y ∂freqMeasure d 1 :=
    (integral_pos_iff_support_of_nonneg hd (iV.sub iU)).2 (pos_iff_ne_zero.mpr hs)
  change 0 < ∫ y, V y - U y ∂freqMeasure d 1 at hi
  rw [integral_sub iV iU] at hi
  have hI : (∫ y, U y ∂freqMeasure d 1) < ∫ y, V y ∂freqMeasure d 1 := by linarith
  have hU : 0 ≤ ∫ y, U y ∂freqMeasure d 1 := integral_nonneg (fun y => sq_nonneg _)
  rw [freqNorm,bounded_eLpNorm_formula F hF M hM bF 2 (by norm_num) (by norm_num),
      freqNorm,bounded_eLpNorm_formula G hG M hM bG 2 (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_natCast]
  exact (ENNReal.rpow_lt_rpow_iff (by norm_num : 0 < (1:ℝ)/2)).mpr
    ((ENNReal.ofReal_lt_ofReal_iff (hU.trans_lt hI)).mpr hI)

/-- Multiplication by a bounded continuous symbol which loses its maximum
a.e. strictly contracts every nonzero continuous L2 input. -/
theorem strict_multiplier_v73_candidate {d : ℕ} (A G : Frequency d → ℂ)
    (hA : Continuous A) (hG : Continuous G) (M N : ℝ) (hM : 0 < M) (hN : 0 ≤ N)
    (bA : ∀ y, ‖A y‖ ≤ M) (bG : ∀ y, ‖G y‖ ≤ N)
    (sA : ∀ᵐ y ∂freqMeasure d 1, ‖A y‖ < M) (hg : freqNorm 1 2 G ≠ 0) :
    freqNorm 1 2 (fun y => A y*G y) < ENNReal.ofReal M * freqNorm 1 2 G := by
  have E : freqNorm 1 2 (fun y => (M:ℂ)*G y) = ENNReal.ofReal M * freqNorm 1 2 G := by
    simpa [freqNorm,Pi.smul_apply,smul_eq_mul,← ofReal_norm_eq_enorm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM]
      using (eLpNorm_const_smul (M:ℂ) G 2 (freqMeasure d 1))
  rw [← E]
  apply strict_l2_comparison_v73_candidate _ _ (hA.mul hG) (continuous_const.mul hG) (M*N) (mul_nonneg hM.le hN)
  · intro y; rw [norm_mul]; exact mul_le_mul (bA y) (bG y) (norm_nonneg _) hM.le
  · intro y; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM]; exact mul_le_mul_of_nonneg_left (bG y) hM.le
  · intro y; rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM]; exact mul_le_mul_of_nonneg_right (bA y) (norm_nonneg _)
  · filter_upwards [sA] with y hy
    intro H
    have hgy : G y ≠ 0 := fun Z => H (by simp [Z])
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM]
    exact mul_lt_mul_of_pos_right hy (norm_pos_iff.mpr hgy)
  · rw [E]; exact mul_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hM)) hg

end Hartley
