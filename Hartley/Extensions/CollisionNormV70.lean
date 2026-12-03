import Hartley.Extensions.CollisionV62
import Hartley.UniformTransforms

open scoped ENNReal BigOperators
namespace Hartley

/-- Exact l1 norm of a finite combination of distinct normalized atoms.
This accounts for the physical weight h^d; no assumption h=1. -/
theorem finite_atom_norm_v70_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (s : Finset (Lattice d)) (c : Lattice d → ℂ) :
    seqNorm h 1 (fun n => ∑ m ∈ s, c m * delta h m n) =
      ENNReal.ofReal (∑ m ∈ s, ‖c m‖) := by
  classical
  let f : Seq d := fun n => ∑ m ∈ s, c m * delta h m n
  have hz : (h:ℂ)^d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hh.ne')
  have hf (n : Lattice d) : f n = if n ∈ s then c n * ((h:ℂ)^d)⁻¹ else 0 := by
    by_cases hn : n ∈ s
    · simp only [if_pos hn]
      unfold f
      rw [Finset.sum_eq_single n]
      · simp [delta]
      · intro m hm hmn; simp [delta,Ne.symm hmn]
      · exact fun H => (H hn).elim
    · simp only [if_neg hn]
      apply Finset.sum_eq_zero
      intro m hm
      have H : n ≠ m := by intro E; exact hn (E ▸ hm)
      simp [delta,H]
  have hsum : Summable (fun n => ‖f n‖) := by
    apply summable_of_ne_finset_zero (s:=s)
    intro n hn; simp [hf n,hn]
  change seqNorm h 1 f = _
  rw [seqNorm_one_real_sum h hh f hsum,tsum_eq_sum (s:=s) (fun n hn => by simp [hf n,hn])]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [hf n,if_pos hn,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  have hp : h^d ≠ 0 := pow_ne_zero _ hh.ne'
  field_simp [hp]

/-- A generic pairwise-distinctness certificate for the four output atoms. -/
theorem collision_locations_v70_candidate {d : ℕ} (m j : Lattice d)
    (hm : m ≠ 0) (hj : j ≠ 0) (he : m ≠ j) (ho : m ≠ -j) :
    m+j ≠ m-j ∧ m+j ≠ j-m ∧ m+j ≠ -m-j ∧
    m-j ≠ j-m ∧ m-j ≠ -m-j ∧ j-m ≠ -m-j := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro H; apply hj; funext k; have E := congrFun H k; simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.zero_apply] at E ⊢; omega
  · intro H; apply hm; funext k; have E := congrFun H k; simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.zero_apply] at E ⊢; omega
  · intro H; apply ho; funext k; have E := congrFun H k; simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.zero_apply] at E ⊢; omega
  · intro H; apply he; funext k; have E := congrFun H k; simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.zero_apply] at E ⊢; omega
  · intro H; apply hm; funext k; have E := congrFun H k; simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.zero_apply] at E ⊢; omega
  · intro H; apply hj; funext k; have E := congrFun H k; simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.zero_apply] at E ⊢; omega

/-- Explicit norm for the opposite collision of the joint Hartley product.
The cancellation at the origin occurs before computing the l1 norm. -/
theorem hartley_opposite_norm_v70_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (m : Lattice d) (hm : m ≠ 0) :
    seqNorm h 1 (convH h (delta h m) (delta h (-m))) = 1 := by
  classical
  have hd : m+m ≠ -m-m := by
    intro E; apply hm; funext k
    have H := congrFun E k
    simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.zero_apply] at H ⊢
    omega
  rw [hartley_opposite_collision_v62_candidate h hh]
  have E : (fun n => (delta h (m+m) n + delta h (-m-m) n)/2) =
      (fun n => ∑ k ∈ ({m+m,-m-m}:Finset (Lattice d)), (1/2:ℂ)*delta h k n) := by
    funext n
    simp [Finset.sum_insert,hd]
    ring
  rw [E,finite_atom_norm_v70_candidate h hh]
  norm_num [Finset.sum_insert,hd,norm_div]

end Hartley
