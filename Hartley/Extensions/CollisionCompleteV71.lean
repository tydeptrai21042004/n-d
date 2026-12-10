import Hartley.Extensions.CollisionNormV70
import Hartley.Extensions.AlgebraClosureV56

open scoped BigOperators ENNReal
namespace Hartley

/-- An indexed family of pairwise distinct normalized atoms has exactly the
sum of its coefficient moduli as its weighted l1 norm. -/
theorem indexed_atom_norm_v71_candidate {d : ℕ} {ι : Type*} [Fintype ι]
    (h : ℝ) (hh : 0 < h) (x : ι → Lattice d) (hx : Function.Injective x)
    (c : ι → ℂ) :
    seqNorm h 1 (fun n => ∑ i, c i * delta h (x i) n) =
      ENNReal.ofReal (∑ i, ‖c i‖) := by
  classical
  let a : Lattice d → ℂ := fun m => if H : ∃ i, x i = m then c (Classical.choose H) else 0
  have ha (i : ι) : a (x i) = c i := by
    unfold a
    rw [dif_pos ⟨i,rfl⟩]
    congr 1
    exact hx (Classical.choose_spec (show ∃ j, x j = x i from ⟨i,rfl⟩))
  have E : (fun n => ∑ i, c i * delta h (x i) n) =
      (fun n => ∑ m ∈ Finset.univ.image x, a m * delta h m n) := by
    funext n
    rw [Finset.sum_image (fun i _ j _ H => hx H)]
    simp only [ha]
  rw [E,finite_atom_norm_v70_candidate h hh,Finset.sum_image (fun i _ j _ H => hx H)]
  simp only [ha]

/-- Every normalized atom has unit weighted l1 norm. -/
theorem all_atom_norm_v71_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (m : Lattice d) :
    seqNorm h 1 (delta h m) = 1 := by
  classical
  have E : delta h m = (fun n => ∑ k ∈ ({m}:Finset (Lattice d)), (1:ℂ) * delta h k n) := by
    funext n; simp
  rw [E,finite_atom_norm_v70_candidate h hh]
  simp

/-- The twofold locations are distinct from zero and each other. -/
theorem doubled_locations_v71_candidate {d : ℕ} (m : Lattice d) (hm : m ≠ 0) :
    m+m ≠ 0 ∧ -m-m ≠ 0 ∧ m+m ≠ -m-m := by
  constructor
  · intro H; apply hm; funext k; have E := congrFun H k
    simp only [Pi.add_apply,Pi.zero_apply] at E ⊢; omega
  constructor
  · intro H; apply hm; funext k; have E := congrFun H k
    simp only [Pi.sub_apply,Pi.neg_apply,Pi.zero_apply] at E ⊢; omega
  · intro H; apply hm; funext k; have E := congrFun H k
    simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.zero_apply] at E ⊢; omega

set_option maxHeartbeats 1500000 in
/-- Explicit three-atom formula for the equal-point Hartley case. -/
theorem hartley_equal_norm_v71_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (m : Lattice d) (hm : m ≠ 0) :
    seqNorm h 1 (convH h (delta h m) (delta h m)) = 2 := by
  classical
  obtain ⟨hp,hn,hd⟩ := doubled_locations_v71_candidate m hm
  let x : Fin 3 → Lattice d := ![m+m,0,-m-m]
  let c : Fin 3 → ℂ := ![1/2,1,-1/2]
  have hx : Function.Injective x := by
    intro i j H
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      first
      | exact hp H
      | exact hp H.symm
      | exact hn H
      | exact hn H.symm
      | exact hd H
      | exact hd H.symm
  have E : convH h (delta h m) (delta h m) = fun n => ∑ i, c i * delta h (x i) n := by
    rw [hartley_equal_collision_v62_candidate h hh]
    funext n; simp [x,c,Fin.sum_univ_succ]; ring
  rw [E,indexed_atom_norm_v71_candidate h hh x hx c]
  norm_num [c,Fin.sum_univ_succ,norm_div]

set_option maxHeartbeats 1500000 in
/-- Generic four-distinct-atom case for both products. -/
theorem generic_collision_norm_v71_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (m j : Lattice d) (hm : m ≠ 0) (hj : j ≠ 0) (he : m ≠ j) (ho : m ≠ -j) :
    seqNorm h 1 (convH h (delta h m) (delta h j)) = 2 ∧
    seqNorm h 1 (convHF h (delta h m) (delta h j)) = 2 := by
  classical
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := collision_locations_v70_candidate m j hm hj he ho
  let x : Fin 4 → Lattice d := ![m+j,m-j,j-m,-m-j]
  have hx : Function.Injective x := by
    intro i k H
    fin_cases i <;> fin_cases k <;> try rfl
    all_goals
      exfalso
      first
      | exact h01 H
      | exact h01 H.symm
      | exact h02 H
      | exact h02 H.symm
      | exact h03 H
      | exact h03 H.symm
      | exact h12 H
      | exact h12 H.symm
      | exact h13 H
      | exact h13 H.symm
      | exact h23 H
      | exact h23 H.symm
  let c : Fin 4 → ℂ := ![1/2,1/2,1/2,-1/2]
  let b : Fin 4 → ℂ := ![1/2,-Complex.I/2,1/2,Complex.I/2]
  have E : convH h (delta h m) (delta h j) = fun n => ∑ i, c i * delta h (x i) n := by
    rw [hartley_delta_formula_v62_candidate h hh]; funext n
    simp [x,c,Fin.sum_univ_succ]; ring
  have F : convHF h (delta h m) (delta h j) = fun n => ∑ i, b i * delta h (x i) n := by
    rw [mixed_delta_formula_v62_candidate h hh]; funext n
    simp [x,b,Fin.sum_univ_succ]; ring
  constructor
  · rw [E,indexed_atom_norm_v71_candidate h hh x hx c]
    norm_num [c,Fin.sum_univ_succ,norm_div]
  · rw [F,indexed_atom_norm_v71_candidate h hh x hx b]
    norm_num [b,Fin.sum_univ_succ,norm_div,norm_neg,Complex.norm_I]

/-- The combined coefficient at the origin in a mixed collision. -/
theorem mixed_collision_coefficient_v71_candidate :
    ‖((1-Complex.I)/2:ℂ)‖ = Real.sqrt 2/2 ∧
    ‖((1+Complex.I)/2:ℂ)‖ = Real.sqrt 2/2 := by
  constructor <;> rw [norm_div] <;> norm_num [Complex.norm_def,Complex.normSq_apply]

set_option maxHeartbeats 1500000 in
/-- Both equal and opposite mixed cases, with coincident terms merged before
computing their norms. -/
theorem mixed_special_norm_v71_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (m : Lattice d) (hm : m ≠ 0) :
    seqNorm h 1 (convHF h (delta h m) (delta h m)) = ENNReal.ofReal (1+Real.sqrt 2/2) ∧
    seqNorm h 1 (convHF h (delta h m) (delta h (-m))) = ENNReal.ofReal (1+Real.sqrt 2/2) := by
  classical
  obtain ⟨hp,hn,hd⟩ := doubled_locations_v71_candidate m hm
  let x : Fin 3 → Lattice d := ![m+m,0,-m-m]
  have hx : Function.Injective x := by
    intro i j H
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      first
      | exact hp H
      | exact hp H.symm
      | exact hn H
      | exact hn H.symm
      | exact hd H
      | exact hd H.symm
  let c : Fin 3 → ℂ := ![1/2,(1-Complex.I)/2,Complex.I/2]
  let b : Fin 3 → ℂ := ![-Complex.I/2,(1+Complex.I)/2,1/2]
  have E : convHF h (delta h m) (delta h m) = fun n => ∑ i, c i * delta h (x i) n := by
    rw [mixed_equal_collision_v62_candidate h hh]; funext n
    simp [x,c,Fin.sum_univ_succ]; ring
  have F : convHF h (delta h m) (delta h (-m)) = fun n => ∑ i, b i * delta h (x i) n := by
    rw [mixed_opposite_collision_v62_candidate h hh]; funext n
    simp [x,b,Fin.sum_univ_succ]; ring
  constructor
  · rw [E,indexed_atom_norm_v71_candidate h hh x hx c]
    simp only [c,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,mixed_collision_coefficient_v71_candidate.1]
    congr 1; norm_num [norm_div,Complex.norm_I] <;> ring
  · rw [F,indexed_atom_norm_v71_candidate h hh x hx b]
    simp only [b,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,mixed_collision_coefficient_v71_candidate.2]
    congr 1; norm_num [norm_div,Complex.norm_I,norm_neg] <;> ring

/-- Mixed right identity defect on a nonzero atom. -/
theorem mixed_zero_right_norm_v71_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (m : Lattice d) (hm : m ≠ 0) :
    seqNorm h 1 (convHF h (delta h m) (delta h 0)) = ENNReal.ofReal (Real.sqrt 2) := by
  classical
  let x : Fin 2 → Lattice d := ![m,-m]
  let c : Fin 2 → ℂ := ![(1-Complex.I)/2,(1+Complex.I)/2]
  have hd : m ≠ -m := fun H => hm (lattice_eq_neg_v62_candidate m H)
  have hx : Function.Injective x := by
    intro i j H
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      first
      | exact hd H
      | exact hd H.symm
  have E : convHF h (delta h m) (delta h 0) = fun n => ∑ i, c i * delta h (x i) n := by
    rw [mixed_delta_formula_v62_candidate h hh]; funext n
    simp [x,c,Fin.sum_univ_succ]; ring
  rw [E,indexed_atom_norm_v71_candidate h hh x hx c]
  simp only [c,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    mixed_collision_coefficient_v71_candidate.1,mixed_collision_coefficient_v71_candidate.2]
  congr 1; ring

/-- Complete joint and mixed point-mass l1 classification, with all four
collision branches. The separable count is a distinct tensor obligation. -/
theorem collision_norms_v71_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (m j : Lattice d) :
    seqNorm h 1 (convH h (delta h m) (delta h j)) =
      (if m = 0 ∨ j = 0 ∨ m = -j then 1 else 2) ∧
    seqNorm h 1 (convHF h (delta h m) (delta h j)) =
      (if m = 0 then 1 else if j = 0 then ENNReal.ofReal (Real.sqrt 2)
       else if m = j ∨ m = -j then ENNReal.ofReal (1+Real.sqrt 2/2) else 2) := by
  classical
  have hm0 (k : Lattice d) := delta_shift_mem_candidate h hh k
  by_cases hm : m = 0
  · subst m
    rw [(convH_unit_actual h hh _ (hm0 j)).1,convHF_left_unit_actual h hh _ (hm0 j)]
    simp [all_atom_norm_v71_candidate h hh]
  by_cases hj : j = 0
  · subst j
    rw [(convH_unit_actual h hh _ (hm0 m)).2,mixed_zero_right_norm_v71_candidate h hh m hm]
    simp [hm,all_atom_norm_v71_candidate h hh]
  by_cases he : m = j
  · subst j
    have hn : m ≠ -m := fun H => hm (lattice_eq_neg_v62_candidate m H)
    simp [hm,hn,hartley_equal_norm_v71_candidate h hh m hm,(mixed_special_norm_v71_candidate h hh m hm).1]
  by_cases ho : m = -j
  · have E : j = -m := by rw [ho,neg_neg]
    subst j
    simp [hm,hartley_opposite_norm_v70_candidate h hh m hm,(mixed_special_norm_v71_candidate h hh m hm).2]
  simp [hm,hj,he,ho,generic_collision_norm_v71_candidate h hh m j hm hj he ho]

end Hartley
