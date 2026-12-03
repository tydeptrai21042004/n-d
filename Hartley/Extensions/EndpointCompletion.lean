import Hartley.SharpFoundations
import Hartley.YoungExponentRegion

open MeasureTheory
open scoped BigOperators ENNReal
namespace Hartley

/-! Additional sharp endpoint candidates for Proposition `prop:sharp`.
All witnesses are finite lattice sequences and use the original weighted K. -/

/-- A four-point lower estimate for the actual ℓ¹ norm at spacing one. -/
theorem four_axis_norm_lower_candidate {d : ℕ} (hd : 0 < d) (u : Seq d)
    (hu : SeqMem 1 1 u)
    (h₁ : ‖u (endpointLine d 1)‖ = 1/2)
    (h₂ : ‖u (endpointLine d (-1))‖ = 1/2)
    (h₃ : ‖u (endpointLine d 3)‖ = 1/2)
    (h₄ : ‖u (endpointLine d (-3))‖ = 1/2) :
    (2 : ℝ≥0∞) ≤ seqNorm 1 1 u := by
  classical
  let s : Finset ℤ := {1,-1,3,-3}
  let e := endpointLine d
  have he := endpointLine_injective d hd
  have hs := seqMem_one_summable 1 (by norm_num) u hu
  have H : (∑ k ∈ s.image e, ‖u k‖) ≤ ∑' k, ‖u k‖ := by
    exact hs.sum_le_tsum _ (fun k _ => norm_nonneg (u k))
  rw [Finset.sum_image (fun x _ y _ E => he E)] at H
  have H' : (2 : ℝ) ≤ ∑' k, ‖u k‖ := by
    norm_num [s,e,h₁,h₂,h₃,h₄] at H
    exact H
  rw [seqNorm_one_real_sum 1 (by norm_num) u hs]
  simpa using ENNReal.ofReal_le_ofReal H'

/-- The input indices 1 and 2 yield four distinct convolution outputs. -/
theorem H_one_one_axis_witness_candidate (d : ℕ) (hd : 0 < d) :
    (2 : ℝ≥0∞) ≤ seqNorm 1 1 (convH 1
      (Finsupp.single (endpointLine d 1) (1 : ℂ))
      (Finsupp.single (endpointLine d 2) (1 : ℂ))) := by
  classical
  apply four_axis_norm_lower_candidate hd
  · exact convH_mem_one 1 (by norm_num) _ _
      (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero _)
      (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero _)
  all_goals rw [convH_point_left]
  all_goals simp only [endpointLine_add, endpointLine_sub, endpointLine_neg,
    Finsupp.single_apply, (endpointLine_injective d hd).eq_iff]
  all_goals norm_num [Complex.norm_div, Complex.norm_neg]

/-- The mixed product has the same four moduli, with imaginary coefficients. -/
theorem HF_one_one_axis_witness_candidate (d : ℕ) (hd : 0 < d) :
    (2 : ℝ≥0∞) ≤ seqNorm 1 1 (convHF 1
      (Finsupp.single (endpointLine d 1) (1 : ℂ))
      (Finsupp.single (endpointLine d 2) (1 : ℂ))) := by
  classical
  apply four_axis_norm_lower_candidate hd
  · exact convHF_mem_one 1 (by norm_num) _ _
      (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero _)
      (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero _)
  all_goals rw [convHF_point_left]
  all_goals simp only [endpointLine_add, endpointLine_sub, endpointLine_neg,
    Finsupp.single_apply, (endpointLine_injective d hd).eq_iff]
  all_goals norm_num [Complex.norm_div, Complex.norm_neg, Complex.norm_I]

/-- Convert an actual unit-pair output lower bound to the optimal constant. -/
theorem K_one_one_axis_lower_candidate {d : ℕ} (B : Targets.Product d)
    (H : (2 : ℝ≥0∞) ≤ seqNorm 1 1 (B 1
      (Finsupp.single (endpointLine d 1) (1 : ℂ))
      (Finsupp.single (endpointLine d 2) (1 : ℂ)))) :
    2 ≤ Targets.K B 1 1 1 1 := by
  let f : FinSeq d := Finsupp.single (endpointLine d 1) 1
  let g : FinSeq d := Finsupp.single (endpointLine d 2) 1
  have hf : f ≠ 0 := by
    intro E
    have J := congrArg (fun u : FinSeq d => u (endpointLine d 1)) E
    simpa [f] using J
  have hg : g ≠ 0 := by
    intro E
    have J := congrArg (fun u : FinSeq d => u (endpointLine d 2)) E
    simpa [g] using J
  have J := K_ge_pair B 1 1 1 1 f g hf hg
  have hfN : seqNorm 1 1 f = 1 := unit_point_norm 1 one_ne_zero _
  have hgN : seqNorm 1 1 g = 1 := unit_point_norm 1 one_ne_zero _
  rw [hfN,hgN,one_mul,div_one] at J
  exact H.trans J

/-- Sharp original ℓ¹ constants for the joint and mixed convolutions. -/
theorem sharp_H_HF_one_one_candidate {d : ℕ} (hd : 0 < d) (h : ℝ) (hh : 0 < h) :
    Targets.K (@convH d) h 1 1 1 = 2 ∧ Targets.K (@convHF d) h 1 1 1 = 2 := by
  have ha : Targets.YoungAdmissible 1 1 1 := by simp [Targets.YoungAdmissible]
  have U := KFull_H_HF_le_two h hh 1 1 1 ha (d := d)
  rw [signed_KFull_eq_K _ hartleyCoeff h hh 1 1 1 ha (convH_eq_signed h),
    signed_KFull_eq_K _ mixedCoeff h hh 1 1 1 ha (convHF_eq_signed h)] at U
  constructor
  · apply le_antisymm U.1
    rw [K_weight_invariant _ h hh 1 1 1 ha (convH_scale h)]
    exact K_one_one_axis_lower_candidate _ (H_one_one_axis_witness_candidate d hd)
  · apply le_antisymm U.2
    rw [K_weight_invariant _ h hh 1 1 1 ha (convHF_scale h)]
    exact K_one_one_axis_lower_candidate _ (HF_one_one_axis_witness_candidate d hd)

/-- The mixed (1,2,2) constant is exactly one, without assuming it. -/
theorem sharp_HF_one_two_candidate {d : ℕ} (hd : 0 < d) (h : ℝ) (hh : 0 < h) :
    Targets.K (@convHF d) h 1 2 2 = 1 := by
  have ha : Targets.YoungAdmissible 1 2 2 := by norm_num [Targets.YoungAdmissible]
  have U := (hyConvolution_candidate d h 1 2 2 hd hh ha (by norm_num) le_rfl le_rfl).1
  rw [signed_KFull_eq_K _ mixedCoeff h hh 1 2 2 ha (convHF_eq_signed h)] at U
  have U' : Targets.K (@convHF d) h 1 2 2 ≤ 1 := by
    simpa [Targets.reciprocal] using U
  exact le_antisymm U' (K_H_HF_lower_one h hh 1 2 2 ha).2

/-- The currently discharged sharp-constant clauses of Proposition `prop:sharp`. -/
theorem sharp_endpoint_subset_v36_candidate {d : ℕ} (hd : 0 < d) (h : ℝ) (hh : 0 < h) :
    Targets.K (@convH d) h 1 1 1 = 2 ∧ Targets.K (@convHF d) h 1 1 1 = 2 ∧
    Targets.K (@convH d) h 1 ⊤ ⊤ = 2 ∧ Targets.K (@convHF d) h 1 ⊤ ⊤ = 2 ∧
    Targets.K (@convHF d) h 1 2 2 = 1 := by
  obtain ⟨A,B⟩ := sharp_H_HF_one_one_candidate hd h hh
  obtain ⟨C,D⟩ := sharp_H_HF_one_top hd h hh
  exact ⟨A,B,C,D,sharp_HF_one_two_candidate hd h hh⟩

end Hartley
