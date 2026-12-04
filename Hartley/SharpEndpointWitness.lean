import Hartley.SeriesFactorization

open scoped BigOperators ENNReal
open MeasureTheory
namespace Hartley

/-! Exact finite witnesses for the (1,∞,∞) endpoint of both Hartley products.
The witnesses are the four-point sequences from Proposition `prop:sharp`. -/

def endpointLine (d : ℕ) (k : ℤ) : Lattice d := fun _ => k

theorem endpointLine_injective (d : ℕ) (hd : 0 < d) :
    Function.Injective (endpointLine d) := by
  intro x y he
  exact congrFun he ⟨0, hd⟩

@[simp]
theorem endpointLine_add (d : ℕ) (x y : ℤ) :
    endpointLine d x + endpointLine d y = endpointLine d (x+y) := rfl

@[simp]
theorem endpointLine_sub (d : ℕ) (x y : ℤ) :
    endpointLine d x - endpointLine d y = endpointLine d (x-y) := rfl

@[simp]
theorem endpointLine_neg (d : ℕ) (x : ℤ) :
    -endpointLine d x = endpointLine d (-x) := rfl

noncomputable def endpointWitness (d : ℕ) (u v : ℂ) : FinSeq d :=
  Finsupp.single (endpointLine d 1) 1 +
  Finsupp.single (endpointLine d (-1)) u +
  Finsupp.single (endpointLine d 3) 1 +
  Finsupp.single (endpointLine d (-3)) v

/-- Exact evaluation of the four-point witness on its integer axis. -/
theorem endpointWitness_axis (d : ℕ) (hd : 0 < d) (u v : ℂ) (k : ℤ) :
    endpointWitness d u v (endpointLine d k) =
    (if (1 : ℤ) = k then 1 else 0) + (if (-1 : ℤ) = k then u else 0) +
    (if (3 : ℤ) = k then 1 else 0) + (if (-3 : ℤ) = k then v else 0) := by
  classical
  simp only [endpointWitness, Finsupp.add_apply, Finsupp.single_apply,
    (endpointLine_injective d hd).eq_iff]

theorem endpointWitness_norm (d : ℕ) (hd : 0 < d) (u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : seqNorm 1 ⊤ (endpointWitness d u v) = 1 := by
  classical
  rw [lattice_norm_top 1 (by norm_num)]
  apply le_antisymm
  · apply iSup_le
    intro x
    by_cases h1 : x = endpointLine d 1
    · subst x
      rw [endpointWitness_axis d hd]
      norm_num
    by_cases h2 : x = endpointLine d (-1)
    · subst x
      rw [endpointWitness_axis d hd]
      norm_num [← ofReal_norm_eq_enorm, hu]
    by_cases h3 : x = endpointLine d 3
    · subst x
      rw [endpointWitness_axis d hd]
      norm_num
    by_cases h4 : x = endpointLine d (-3)
    · subst x
      rw [endpointWitness_axis d hd]
      norm_num [← ofReal_norm_eq_enorm, hv]
    simp [endpointWitness, Finsupp.single_apply, h1, h2, h3, h4,
      Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]
  · calc
      1 = ‖endpointWitness d u v (endpointLine d 1)‖ₑ := by
        rw [endpointWitness_axis d hd]
        norm_num
      _ ≤ (⨆ x : Lattice d, (‖endpointWitness d u v x‖ₑ : ℝ≥0∞)) :=
        le_iSup (fun x : Lattice d => (‖endpointWitness d u v x‖ₑ : ℝ≥0∞))
          (endpointLine d 1)

/-- Exact one-point input reduction; the second input need not be finitely supported. -/
theorem convH_point_left {d : ℕ} (m z : Lattice d) (g : Seq d) :
    convH 1 (Finsupp.single m (1 : ℂ)) g z =
      (g (z-m) + g (m-z) + g (z+m) - g (-z-m))/2 := by
  classical
  unfold convH
  rw [tsum_eq_single m]
  · simp only [Complex.ofReal_one, one_pow, Finsupp.single_eq_same, one_mul]
    ring
  · intro n hn
    simp [Finsupp.single_apply, hn, Ne.symm hn]

theorem convHF_point_left {d : ℕ} (m z : Lattice d) (g : Seq d) :
    convHF 1 (Finsupp.single m (1 : ℂ)) g z =
      (g (z-m) + g (z+m) + Complex.I*g (-z-m) - Complex.I*g (m-z))/2 := by
  classical
  unfold convHF
  rw [tsum_eq_single m]
  · simp only [Complex.ofReal_one, one_pow, Finsupp.single_eq_same, one_mul]
    ring
  · intro n hn
    simp [Finsupp.single_apply, hn, Ne.symm hn]

theorem endpoint_H_value (d : ℕ) (hd : 0 < d) :
    convH 1 (Finsupp.single (endpointLine d 1) (1 : ℂ))
      (endpointWitness d 1 (-1)) (endpointLine d 2) = 2 := by
  rw [convH_point_left]
  simp only [endpointLine_add, endpointLine_sub, endpointLine_neg, endpointWitness_axis d hd]
  norm_num

theorem endpoint_HF_value (d : ℕ) (hd : 0 < d) :
    convHF 1 (Finsupp.single (endpointLine d 1) (1 : ℂ))
      (endpointWitness d Complex.I (-Complex.I)) (endpointLine d 2) = 2 := by
  rw [convHF_point_left]
  simp only [endpointLine_add, endpointLine_sub, endpointLine_neg, endpointWitness_axis d hd]
  norm_num [Complex.I_mul_I]

/-- A concrete nonzero finite pair yields a lower bound on the original K. -/
theorem K_ge_pair {d : ℕ} (B : Targets.Product d) (h : ℝ) (p q r : ℝ≥0∞)
    (f g : FinSeq d) (hf : f ≠ 0) (hg : g ≠ 0) :
    seqNorm h r (B h f g) / (seqNorm h p f * seqNorm h q g) ≤ Targets.K B h p q r := by
  unfold Targets.K
  exact (le_iSup (fun v : {v : FinSeq d // v ≠ 0} =>
    seqNorm h r (B h f v.val) / (seqNorm h p f * seqNorm h q v.val)) ⟨g,hg⟩).trans
    (le_iSup (fun u : {u : FinSeq d // u ≠ 0} => ⨆ v : {v : FinSeq d // v ≠ 0},
      seqNorm h r (B h u.val v.val) / (seqNorm h p u.val * seqNorm h q v.val)) ⟨f,hf⟩)

/-- The exact endpoint lower bound from a unit point and the four-point witness. -/
theorem endpoint_lower_two {d : ℕ} (hd : 0 < d) (B : Targets.Product d)
    (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (H : B 1 (Finsupp.single (endpointLine d 1) (1 : ℂ))
      (endpointWitness d u v) (endpointLine d 2) = 2) :
    2 ≤ Targets.K B 1 1 ⊤ ⊤ := by
  let f : FinSeq d := Finsupp.single (endpointLine d 1) 1
  let g := endpointWitness d u v
  have hf : f ≠ 0 := by
    intro he
    have E := congrArg (fun x : FinSeq d => x (endpointLine d 1)) he
    simpa [f] using E
  have hg : g ≠ 0 := by
    intro he
    have E := congrArg (fun x : FinSeq d => x (endpointLine d 1)) he
    simp only [g, endpointWitness_axis d hd, Finsupp.zero_apply] at E
    norm_num at E
  have hfn : seqNorm 1 1 f = 1 := unit_point_norm 1 (by norm_num) _
  have hgn : seqNorm 1 ⊤ g = 1 := endpointWitness_norm d hd u v hu hv
  have hn : (2 : ℝ≥0∞) ≤ seqNorm 1 ⊤ (B 1 f g) := by
    rw [lattice_norm_top 1 (by norm_num)]
    calc
      _ = ‖B 1 f g (endpointLine d 2)‖ₑ := by
        change (2 : ℝ≥0∞) = ‖B 1 (Finsupp.single (endpointLine d 1) (1 : ℂ))
          (endpointWitness d u v) (endpointLine d 2)‖ₑ
        rw [H]
        norm_num [← ofReal_norm_eq_enorm]
      _ ≤ (⨆ x : Lattice d, (‖B 1 f g x‖ₑ : ℝ≥0∞)) :=
        le_iSup (fun x : Lattice d => (‖B 1 f g x‖ₑ : ℝ≥0∞))
          (endpointLine d 2)
  have HR := K_ge_pair B 1 1 ⊤ ⊤ f g hf hg
  rw [hfn,hgn,one_mul,div_one] at HR
  exact hn.trans HR

/-- Sharp (1,∞,∞) constants at every positive spacing, for both products. -/
theorem sharp_H_HF_one_top {d : ℕ} (hd : 0 < d) (h : ℝ) (hh : 0 < h) :
    Targets.K (@convH d) h 1 ⊤ ⊤ = 2 ∧ Targets.K (@convHF d) h 1 ⊤ ⊤ = 2 := by
  have ha : Targets.YoungAdmissible 1 ⊤ ⊤ := by simp [Targets.YoungAdmissible]
  have U := KFull_H_HF_le_two h hh 1 ⊤ ⊤ ha (d := d)
  rw [signed_KFull_eq_K _ hartleyCoeff h hh 1 ⊤ ⊤ ha (convH_eq_signed h),
      signed_KFull_eq_K _ mixedCoeff h hh 1 ⊤ ⊤ ha (convHF_eq_signed h)] at U
  constructor
  · apply le_antisymm U.1
    rw [K_weight_invariant _ h hh 1 ⊤ ⊤ ha (convH_scale h)]
    exact endpoint_lower_two hd _ 1 (-1) (by simp) (by simp) (endpoint_H_value d hd)
  · apply le_antisymm U.2
    rw [K_weight_invariant _ h hh 1 ⊤ ⊤ ha (convHF_scale h)]
    exact endpoint_lower_two hd _ Complex.I (-Complex.I) (by simp) (by simp) (endpoint_HF_value d hd)

end Hartley
