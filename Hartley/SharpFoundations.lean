import Hartley.TransportAlgebra
import Hartley.TransformCompression
import Hartley.SharpEndpointWitness

open scoped ENNReal BigOperators
open MeasureTheory
namespace Hartley

/-- The precise weighted norm of a unit coefficient, for all positive
extended exponents, including infinity. -/
theorem weighted_unit_point_norm {d : ℕ} (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞)
    (hp : p ≠ 0) (m : Lattice d) :
    seqNorm h p (Finsupp.single m (1 : ℂ)) =
      (ENNReal.ofReal (h^d)) ^ (Targets.reciprocal p) := by
  rw [seqNorm_weight h hh p,unit_point_norm p hp, mul_one]

/-- The embedding bound is attained for every exponent pair, with exactly
the ENNReal weight appearing in the existing inequality candidate. -/
theorem embedding_weight_attained {d : ℕ} (h : ℝ) (hh : 0 < h) (p q : ℝ≥0∞)
    (hp : p ≠ 0) (hpq : p ≤ q) :
    ∃ f : Seq d, f ≠ 0 ∧ SeqMem h p f ∧
      seqNorm h q f = (ENNReal.ofReal (h^d)) ^ (Targets.reciprocal q-Targets.reciprocal p) *
        seqNorm h p f := by
  classical
  let f : FinSeq d := Finsupp.single 0 1
  have hf : (f : Seq d) ≠ 0 := by
    intro H
    have E := congrFun H (0 : Lattice d)
    simp [f] at E
  have hq : q ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hp).trans_le hpq)
  refine ⟨f,hf,finsupp_seqMem h hh p hp f,?_⟩
  dsimp [f]
  rw [weighted_unit_point_norm h hh q hq,weighted_unit_point_norm h hh p hp]
  have hw : ENNReal.ofReal (h^d) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hh d))
  rw [← ENNReal.rpow_add _ _ hw ENNReal.ofReal_ne_top,sub_add_cancel]

/-- A point mass simultaneously certifies that the l2 norm supremum is
nonempty. The upper estimate follows from the actual weighted l2 isometry. -/
theorem phiNorm_two_of_isometry {d : ℕ} (A : Seq d → Seq d) (h : ℝ) (hh : 0 < h)
    (hA : ∀ f, seqNorm h 2 (A f) = seqNorm h 2 f) : Targets.PhiNorm A h 2 = 1 := by
  classical
  unfold Targets.PhiNorm
  have ratio (f : {f : Seq d // f ≠ 0 ∧ SeqMem h 2 f}) :
      seqNorm h 2 (A f.val) / seqNorm h 2 f.val = 1 := by
    rw [hA]
    have h0 := seqNorm_ne_zero_of_ne_zero h hh 2 (by norm_num) f.val f.property.1
    have ht := f.property.2.2.ne
    exact ENNReal.div_self h0 ht
  let v : FinSeq d := Finsupp.single 0 1
  have hv : (v : Seq d) ≠ 0 := by
    intro H
    have E := congrFun H (0 : Lattice d)
    simp [v] at E
  let f : {f : Seq d // f ≠ 0 ∧ SeqMem h 2 f} :=
    ⟨v,hv,finsupp_seqMem h hh 2 (by norm_num) v⟩
  apply le_antisymm
  · exact iSup_le (fun u => (ratio u).le)
  · calc
      1 = seqNorm h 2 (A f.val) / seqNorm h 2 f.val := (ratio f).symm
      _ ≤ _ := le_iSup (fun u : {u : Seq d // u ≠ 0 ∧ SeqMem h 2 u} =>
        seqNorm h 2 (A u.val) / seqNorm h 2 u.val) f

theorem sharpPhiNorms_two {d : ℕ} (h : ℝ) (hh : 0 < h) :
    Targets.PhiNorm (@phi d) h 2 = 1 ∧ Targets.PhiNorm (@phiInv d) h 2 = 1 ∧
    Targets.PhiNorm (@tensorPhi d) h 2 = 1 ∧ Targets.PhiNorm (@tensorPhiInv d) h 2 = 1 :=
  ⟨phiNorm_two_of_isometry _ h hh (phi_seqNorm_two h hh),
   phiNorm_two_of_isometry _ h hh (phiInv_seqNorm_two h hh),
   phiNorm_two_of_isometry _ h hh (tensor_seqNorm_two h hh),
   phiNorm_two_of_isometry _ h hh (tensorInv_seqNorm_two h hh)⟩

/-- The lower bound one for both direct Hartley convolution constants follows
from the same actual unit pair. No frequency space is needed. -/
theorem K_H_HF_lower_one {d : ℕ} (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞)
    (ha : Targets.YoungAdmissible p q r) :
    1 ≤ Targets.K (@convH d) h p q r ∧ 1 ≤ Targets.K (@convHF d) h p q r := by
  rw [K_weight_invariant (@convH d) h hh p q r ha (convH_scale h),
    K_weight_invariant (@convHF d) h hh p q r ha (convHF_scale h)]
  let f : FinSeq d := Finsupp.single 0 1
  have hf : f ≠ 0 := by
    intro H
    have E := congrArg (fun g : FinSeq d => g 0) H
    simp [f] at E
  have E : (f : Seq d) = delta 1 0 := by
    funext n
    by_cases hn : n = 0
    · subst n
      simp [f, delta]
    · simp [f, delta, hn]
  have hp : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.1)
  have hq : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.2.1)
  have hr : r ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.2.2.1)
  have H : convH 1 f f = (f : Seq d) := by
    rw [E]
    exact (convH_unit_actual 1 (by norm_num) _ (delta_mem_one 1 (by norm_num))).1
  have M : convHF 1 f f = (f : Seq d) := by
    rw [E]
    exact convHF_left_unit_actual 1 (by norm_num) _ (delta_mem_one 1 (by norm_num))
  have L := K_ge_pair (@convH d) 1 p q r f f hf hf
  have R := K_ge_pair (@convHF d) 1 p q r f f hf hf
  rw [H] at L
  rw [M] at R
  dsimp [f] at L R
  rw [unit_point_norm r hr,unit_point_norm p hp,unit_point_norm q hq] at L R
  simpa using And.intro L R

end Hartley
