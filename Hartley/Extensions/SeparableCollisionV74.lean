import Hartley.Extensions.CollisionCompleteV71
import Hartley.Extensions.FourierBasicComplete
import Hartley.Extensions.HYNonattainmentV73

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-- Arbitrary (not necessarily identical) one-dimensional factors. -/
theorem infiniteTensor_sep_v74_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Fin d → Seq 1) (hf : ∀ j, SeqMem h 1 (f j)) (y : Frequency d) :
    sepHartley h (infiniteTensor f) y = ∏ j, jointHartley h (f j) (fun _ => y j) := by
  let F : Fin d → ℤ → ℂ := fun j k =>
    f j (lineLatticeEquiv k) * (cas (h * (k:ℝ) * y j) : ℂ)
  have hs (j : Fin d) : Summable (fun k => ‖F j k‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
      ((lineLatticeEquiv.summable_iff.mpr (seqMem_one_summable h hh _ (hf j))).mul_right (Real.sqrt 2))
    intro k
    dsimp only [F]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (cas_abs_bound _) (norm_nonneg _)
  unfold sepHartley
  have E : (fun n : Lattice d => infiniteTensor f n * ∏ j, (cas (h*(n j:ℝ)*y j):ℂ)) =
      fun n => ∏ j, F j (n j) := by
    funext n; simp only [infiniteTensor,F,Finset.prod_mul_distrib]
  rw [E,(lattice_product_series_candidate d F hs).2]
  have T (j : Fin d) : (∑' k, F j k) = ∑' n : Lattice 1,
      f j n * (cas (phase h n (fun _ => y j)):ℂ) := by
    rw [← lineLatticeEquiv.tsum_eq]
    apply tsum_congr; intro k
    simp [F,phase,lineLatticeEquiv,mul_assoc]
  simp_rw [T,jointHartley,pow_one,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Product of coordinate point masses retains the physical normalization. -/
theorem tensor_delta_v74_candidate {d : ℕ} (h : ℝ) (m : Lattice d) :
    infiniteTensor (fun j => delta h (lineLatticeEquiv (m j))) = delta h m := by
  classical
  funext n
  by_cases he : n=m
  · subst n
    simp [infiniteTensor,delta,Finset.prod_const]
  · have H : ∃ j, n j ≠ m j := by
      by_contra! H; exact he (funext H)
    obtain ⟨j,hj⟩ := H
    rw [show delta h m n = 0 by simp [delta,he]]
    unfold infiniteTensor
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    have hj' : lineLatticeEquiv (n j) ≠ lineLatticeEquiv (m j) :=
      fun E => hj (lineLatticeEquiv.injective E)
    change delta h (lineLatticeEquiv (m j)) (lineLatticeEquiv (n j)) = 0
    simp only [delta, if_neg hj']

/-- Factorization of separable convolution on arbitrary distinct factors. -/
theorem infiniteTensor_convSep_v74_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f g : Fin d → Seq 1) (hf : ∀ j, SeqMem h 1 (f j)) (hg : ∀ j, SeqMem h 1 (g j)) :
    convSep h (infiniteTensor f) (infiniteTensor g) = infiniteTensor (fun j => convH h (f j) (g j)) := by
  have hF := (infiniteTensor_l1_candidate h hh f hf).1
  have hG := (infiniteTensor_l1_candidate h hh g hg).1
  have hm (j : Fin d) := convH_mem_one h hh (f j) (g j) (hf j) (hg j)
  apply sep_absolute_injective_candidate h hh _ _ (convSep_mem_one h hh _ _ hF hG)
    (infiniteTensor_l1_candidate h hh _ hm).1
  funext y
  rw [separable_convolution_factorization h hh _ _ hF hG,
    infiniteTensor_sep_v74_candidate h hh f hf,infiniteTensor_sep_v74_candidate h hh g hg,
    infiniteTensor_sep_v74_candidate h hh _ hm,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  exact (joint_convolution_factorization h hh _ _ (hf j) (hg j) _).symm

/-- Count exactly the coordinates at which no cancellation occurs. -/
theorem sep_collision_norm_v74_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (m k : Lattice d) :
    seqNorm h 1 (convSep h (delta h m) (delta h k)) =
      (2:ℝ≥0∞) ^ ((Finset.univ.filter (fun j : Fin d => m j ≠ 0 ∧ k j ≠ 0 ∧ m j+k j ≠ 0)).card) := by
  classical
  let f : Fin d → Seq 1 := fun j => delta h (lineLatticeEquiv (m j))
  let g : Fin d → Seq 1 := fun j => delta h (lineLatticeEquiv (k j))
  have hf (j : Fin d) := delta_shift_mem_candidate h hh (lineLatticeEquiv (m j))
  have hg (j : Fin d) := delta_shift_mem_candidate h hh (lineLatticeEquiv (k j))
  rw [← tensor_delta_v74_candidate h m,← tensor_delta_v74_candidate h k]
  change seqNorm h 1 (convSep h (infiniteTensor f) (infiniteTensor g)) = _
  rw [infiniteTensor_convSep_v74_candidate h hh f g hf hg,
    (infiniteTensor_l1_candidate h hh _ (fun j => convH_mem_one h hh _ _ (hf j) (hg j))).2]
  have E (j : Fin d) : seqNorm h 1 (convH h (f j) (g j)) =
      if m j ≠ 0 ∧ k j ≠ 0 ∧ m j+k j ≠ 0 then 2 else 1 := by
    dsimp [f,g]
    rw [(collision_norms_v71_candidate h hh _ _).1]
    have A : lineLatticeEquiv (m j) = 0 ↔ m j = 0 := by simp [lineLatticeEquiv,funext_iff]
    have B : lineLatticeEquiv (k j) = 0 ↔ k j = 0 := by simp [lineLatticeEquiv,funext_iff]
    have C : lineLatticeEquiv (m j) = -lineLatticeEquiv (k j) ↔ m j+k j = 0 := by
      simp [lineLatticeEquiv,funext_iff,eq_neg_iff_add_eq_zero]
    simp only [A,B,C]
    by_cases H : m j = 0 ∨ k j = 0 ∨ m j+k j = 0
    · have H' : ¬ (m j ≠ 0 ∧ k j ≠ 0 ∧ m j+k j ≠ 0) := by tauto
      rw [if_pos H, if_neg H']
    · have H' : m j ≠ 0 ∧ k j ≠ 0 ∧ m j+k j ≠ 0 := by tauto
      rw [if_neg H, if_pos H']
  change (∏ j : Fin d, seqNorm h 1 (convH h (f j) (g j))) = _
  calc
    _ = ∏ j : Fin d, (if m j ≠ 0 ∧ k j ≠ 0 ∧ m j+k j ≠ 0 then (2:ℝ≥0∞) else 1) :=
      Finset.prod_congr rfl (fun j _ => E j)
    _ = ∏ j ∈ Finset.univ.filter (fun j : Fin d => m j ≠ 0 ∧ k j ≠ 0 ∧ m j+k j ≠ 0), (2:ℝ≥0∞) := by
      rw [Finset.prod_filter]
    _ = _ := by rw [Finset.prod_const]

/-- The spacing independence claimed in the sharp-constant proposition,
for each of the three actual products and every admissible exponent triple. -/
theorem sharp_spacing_v74_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞)
    (ha : Targets.YoungAdmissible p q r) :
    Targets.K (@convH d) h p q r = Targets.K (@convH d) 1 p q r ∧
    Targets.K (@convHF d) h p q r = Targets.K (@convHF d) 1 p q r ∧
    Targets.K (@convSep d) h p q r = Targets.K (@convSep d) 1 p q r :=
  ⟨K_weight_invariant _ h hh p q r ha (convH_scale h),
   K_weight_invariant _ h hh p q r ha (convHF_scale h),
   K_weight_invariant _ h hh p q r ha (convSep_scale_candidate h)⟩

end Hartley
