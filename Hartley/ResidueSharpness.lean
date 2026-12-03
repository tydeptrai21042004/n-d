import Hartley.ReconstructionComplete
import Hartley.HYEndpoints

open MeasureTheory
open scoped BigOperators ENNReal
namespace Hartley

/-! Sharp sparse reconstruction on the actual periodic grid. The residue
class 1 modulo 4 alone suffices; there is no floating-point test in the proof. -/

theorem cas_add_pi_abs_candidate (x : ℝ) : |cas (x + Real.pi)| = |cas x| := by
  have E : cas (x + Real.pi) = -cas x := by
    simp [cas, Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi] <;> ring
  rw [E, abs_neg]

theorem cas_quarter_residue_candidate (j : ℕ) :
    |cas (Real.pi/4 + (j : ℝ)*Real.pi)| = Real.sqrt 2 := by
  induction j with
  | zero => simp [cas_quarter_pi, Real.sqrt_nonneg]
  | succ j ih =>
    rw [show Real.pi/4 + ((j+1 : ℕ) : ℝ)*Real.pi =
        (Real.pi/4 + (j : ℝ)*Real.pi) + Real.pi by push_cast; ring,
      cas_add_pi_abs_candidate, ih]

-- Use an explicit multiple of eight to avoid divisibility side conditions
-- throughout the modular computation.
def residueIndex (l : ℕ) (j : Fin (2*l)) : ZMod (8*l) := ((4*j.val+1 : ℕ) : ZMod (8*l))

theorem residueIndex_val_candidate (l : ℕ) [NeZero (8*l)] (j : Fin (2*l)) :
    (residueIndex l j).val = 4*j.val+1 := by
  have H : 4*j.val+1 < 8*l := by omega
  simp [residueIndex, ZMod.val_natCast, Nat.mod_eq_of_lt H]

theorem residueIndex_injective_candidate (l : ℕ) [NeZero (8*l)] :
    Function.Injective (residueIndex l) := by
  intro j k E
  have H := congrArg ZMod.val E
  rw [residueIndex_val_candidate, residueIndex_val_candidate] at H
  exact Fin.ext (by omega)

theorem residue_row_val_candidate (l : ℕ) [NeZero (8*l)] (hl : 0 < l) :
    ((l : ZMod (8*l))).val = l := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem residue_phase_candidate (l : ℕ) [NeZero (8*l)] (hl : 0 < l) (j : Fin (2*l)) :
    2*Real.pi / ((8*l : ℕ) : ℝ) * ((l : ZMod (8*l)).val : ℝ) *
      ((residueIndex l j).val : ℝ) = Real.pi/4 + (j.val : ℝ)*Real.pi := by
  rw [residue_row_val_candidate l hl, residueIndex_val_candidate]
  have H : (l : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hl)
  push_cast
  field_simp [H] <;> ring

-- A row with every coordinate equal to m/8. The product residue class
-- has exactly (m/4)^d elements, each attaining the kernel maximum.
def sepResidueGrid (l d : ℕ) (a : Fin d → Fin (2*l)) : Grid (8*l) d :=
  fun j => residueIndex l (a j)

theorem sepResidueGrid_injective_candidate (l d : ℕ) [NeZero (8*l)] :
    Function.Injective (sepResidueGrid l d) := by
  intro a b E
  funext j
  exact residueIndex_injective_candidate l (congrFun E j)

theorem sepResidueGrid_max_candidate (l d : ℕ) [NeZero (8*l)] (hl : 0 < l)
    (a : Fin d → Fin (2*l)) :
    |finiteSepKernel (fun _ => (l : ZMod (8*l))) (sepResidueGrid l d a)| = (Real.sqrt 2)^d := by
  unfold finiteSepKernel
  rw [Finset.abs_prod]
  calc
    _ = ∏ _j : Fin d, Real.sqrt 2 := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [show sepResidueGrid l d a j = residueIndex l (a j) from rfl,
        residue_phase_candidate l hl, cas_quarter_residue_candidate]
    _ = _ := by simp

-- Only the first coordinate is restricted in the joint case.
def jointResidueGrid (l d : ℕ) (a : Fin (2*l) × Grid (8*l) d) : Grid (8*l) (d+1) :=
  Fin.cons (residueIndex l a.1) a.2

theorem jointResidueGrid_injective_candidate (l d : ℕ) [NeZero (8*l)] :
    Function.Injective (jointResidueGrid l d) := by
  intro a b E
  apply Prod.ext
  · apply residueIndex_injective_candidate l
    simpa [jointResidueGrid] using congrFun E (0 : Fin (d+1))
  · funext j
    simpa [jointResidueGrid] using congrFun E j.succ

theorem jointResidueGrid_max_candidate (l d : ℕ) [NeZero (8*l)] (hl : 0 < l)
    (a : Fin (2*l) × Grid (8*l) d) :
    |finiteJointKernel (Fin.cons (l : ZMod (8*l)) (fun _ : Fin d => 0))
      (jointResidueGrid l d a)| = Real.sqrt 2 := by
  unfold finiteJointKernel
  rw [Fin.sum_univ_succ]
  simp only [jointResidueGrid, Fin.cons_zero, Fin.cons_succ, ZMod.val_zero,
    Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [← mul_assoc, residue_phase_candidate l hl, cas_quarter_residue_candidate]

-- The finite support is chosen as a subset of a concrete image. This
-- works for every integer s in the paper's sharpness range, not only s=1.
theorem maximal_row_subset_candidate {I X : Type*} [Fintype I] [Fintype X]
    (e : I → X) (he : Function.Injective e) (A : X → X → ℝ) (n : X) (M : ℝ)
    (hmax : ∀ a, |A n (e a)| = M) (s : ℕ) (hs : s ≤ Fintype.card I) :
    ∃ S : Finset X, S.card = s ∧ ∀ k ∈ S, |A n k| = M := by
  classical
  let U : Finset X := Finset.univ.image e
  have hU : U.card = Fintype.card I := by
    simp [U, Finset.card_image_of_injective _ he]
  obtain ⟨S,hSU,hcard⟩ := Finset.exists_subset_card_eq (s := U) (by simpa [hU] using hs)
  refine ⟨S,hcard,?_⟩
  intro k hk
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp (hSU hk)
  exact hmax a

theorem sep_sparse_sharp_residue_candidate (l d s : ℕ) [NeZero (8*l)]
    (hl : 0 < l) (hs : s ≤ (2*l)^d) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ (E : Grid (8*l) d → ℂ) (S : Finset (Grid (8*l) d)),
      S.card = s ∧ (∀ k ∉ S, E k = 0) ∧ (∀ k, ‖E k‖ ≤ δ) ∧
      ‖finiteInverse finiteSepKernel E (fun _ => (l : ZMod (8*l)))‖ =
      (Fintype.card (Grid (8*l) d) : ℝ)⁻¹ * ((s : ℝ)*(Real.sqrt 2)^d*δ) := by
  classical
  obtain ⟨S,hS,hM⟩ := maximal_row_subset_candidate (sepResidueGrid l d)
    (sepResidueGrid_injective_candidate l d) finiteSepKernel (fun _ => (l : ZMod (8*l)))
    ((Real.sqrt 2)^d) (sepResidueGrid_max_candidate l d hl) s (by simpa using hs)
  obtain ⟨E,hE,hzero,hval⟩ := finiteInverse_sparse_attainment finiteSepKernel
    (fun _ => (l : ZMod (8*l))) S _ δ (by positivity) hδ hM
  exact ⟨E,S,hS,hzero,hE,by simpa [hS] using hval⟩

theorem joint_sparse_sharp_residue_candidate (l d s : ℕ) [NeZero (8*l)]
    (hl : 0 < l) (hs : s ≤ (2*l)*(8*l)^d) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ (E : Grid (8*l) (d+1) → ℂ) (S : Finset (Grid (8*l) (d+1))),
      S.card = s ∧ (∀ k ∉ S, E k = 0) ∧ (∀ k, ‖E k‖ ≤ δ) ∧
      ‖finiteInverse finiteJointKernel E (Fin.cons (l : ZMod (8*l)) (fun _ : Fin d => 0))‖ =
      (Fintype.card (Grid (8*l) (d+1)) : ℝ)⁻¹ * ((s : ℝ)*Real.sqrt 2*δ) := by
  classical
  obtain ⟨S,hS,hM⟩ := maximal_row_subset_candidate (jointResidueGrid l d)
    (jointResidueGrid_injective_candidate l d) finiteJointKernel
    (Fin.cons (l : ZMod (8*l)) (fun _ : Fin d => 0)) (Real.sqrt 2)
    (jointResidueGrid_max_candidate l d hl) s (by simpa using hs)
  obtain ⟨E,hE,hzero,hval⟩ := finiteInverse_sparse_attainment finiteJointKernel
    (Fin.cons (l : ZMod (8*l)) (fun _ : Fin d => 0)) S _ δ (by positivity) hδ hM
  exact ⟨E,S,hS,hzero,hE,by simpa [hS] using hval⟩

end Hartley
