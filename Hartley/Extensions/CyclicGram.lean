import Hartley.FourierInterpolation
import Hartley.Extensions.FiniteGridExtras

open scoped BigOperators ENNReal
namespace Hartley

/-! Exact cyclic-grid Gram identities. Unlike eventual quadrature, these
work at the specified grid size, including aliased sum frequencies. -/

noncomputable def cyclicValEquiv (m : ℕ) [NeZero m] : ZMod m ≃ Fin m :=
  Equiv.ofBijective (fun k => ⟨k.val, ZMod.val_lt k⟩) (by
    constructor
    · intro x y E
      have H := congrArg Fin.val E
      calc
        x = (x.val : ZMod m) := (ZMod.natCast_zmod_val x).symm
        _ = (y.val : ZMod m) := by rw [H]
        _ = y := ZMod.natCast_zmod_val y
    · intro k
      refine ⟨(k.val : ZMod m), Fin.ext ?_⟩
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt])

/-- Reduce any integer frequency modulo m before applying the finite
geometric-series identity; the phase difference is an integral period. -/
theorem cyclic_circle_sum_candidate (m : ℕ) [NeZero m] (u : ℤ) :
    (∑ k : ZMod m, fourierKernel ((u:ℝ)*(2*Real.pi*k.val/m))) =
      if (m:ℤ) ∣ u then (m:ℂ) else 0 := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmI : 0 < (m:ℤ) := by exact_mod_cast hm
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  let v : ℤ := u % (m:ℤ)
  have hv0 : 0 ≤ v := Int.emod_nonneg _ hmI.ne'
  have hv1 : v < (m:ℤ) := Int.emod_lt_of_pos _ hmI
  have huv : u = v + (m:ℤ)*(u / (m:ℤ)) := by
    exact (Int.emod_add_ediv u (m:ℤ)).symm
  have E (k : ZMod m) : fourierKernel ((u:ℝ)*(2*Real.pi*k.val/m)) =
      fourierKernel ((v:ℝ)*(2*Real.pi*k.val/m)) := by
    have H : (u:ℝ)*(2*Real.pi*k.val/m) =
        (v:ℝ)*(2*Real.pi*k.val/m) + (((u/(m:ℤ))*(k.val:ℤ):ℤ):ℝ)*(2*Real.pi) := by
      rw [show (u:ℝ) = (v:ℝ)+(m:ℝ)*((u/(m:ℤ):ℤ):ℝ) by exact_mod_cast huv]
      push_cast
      field_simp [hmR] <;> ring
    rw [H,fourierKernel_period_shift]
  simp_rw [E]
  let e := cyclicValEquiv m
  have R : (∑ k : ZMod m, fourierKernel ((v:ℝ)*(2*Real.pi*k.val/m))) =
      ∑ k : Fin m, fourierKernel ((v:ℝ)*(2*Real.pi*k.val/m)) := by
    exact e.sum_comp (fun k : Fin m => fourierKernel ((v:ℝ)*(2*Real.pi*k.val/m)))
  rw [R,quadrature_circle_sum_candidate v m hm]
  · have H : v = 0 ↔ (m:ℤ) ∣ u := by
      dsimp [v]
      first | exact Int.emod_eq_zero_iff_dvd | exact?
    rw [H]
  · rw [abs_of_nonneg (by exact_mod_cast hv0)]
    exact_mod_cast hv1

noncomputable def cyclicFrequency {m d : ℕ} [NeZero m] (k : Grid m d) : Frequency d :=
  fun j => 2*Real.pi*(k j).val/m

def cyclicLift {m d : ℕ} [NeZero m] (n : Grid m d) : Lattice d := fun j => (n j).val

noncomputable def cyclicCharacter {m d : ℕ} [NeZero m] (u : Lattice d) (k : Grid m d) : ℂ :=
  fourierKernel (phase 1 u (cyclicFrequency k))

/-- Character orthogonality for all aliased integer frequencies. -/
theorem cyclic_character_sum_candidate {m d : ℕ} [NeZero m] (u : Lattice d) :
    (∑ k : Grid m d, cyclicCharacter u k) =
      if ∀ j, (m:ℤ) ∣ u j then (m:ℂ)^d else 0 := by
  classical
  unfold cyclicCharacter
  simp_rw [character_product,cyclicFrequency]
  rw [← Fintype.prod_sum]
  simp_rw [cyclic_circle_sum_candidate]
  by_cases H : ∀ j, (m:ℤ) ∣ u j
  · simp [H]
  · obtain ⟨j,hj⟩ := not_forall.mp H
    rw [if_neg H, Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)]

theorem cyclic_lift_sub_divisible_candidate {m d : ℕ} [NeZero m] (n l : Grid m d) :
    (∀ j, (m:ℤ) ∣ (cyclicLift n - cyclicLift l) j) ↔ n = l := by
  constructor
  · intro H
    funext j
    obtain ⟨q,hq⟩ := H j
    have E : ((n j).val:ℤ)-((l j).val:ℤ) = (m:ℤ)*q := hq
    have Ec := congrArg (fun x : ℤ => (x : ZMod m)) E
    have Ez : n j - l j = 0 := by
      simpa [Int.cast_sub,Int.cast_mul, ZMod.natCast_zmod_val] using Ec
    exact sub_eq_zero.mp Ez
  · rintro rfl j
    simp

theorem cyclic_character_sub_candidate {m d : ℕ} [NeZero m] (n l : Grid m d) :
    (∑ k : Grid m d, cyclicCharacter (cyclicLift n - cyclicLift l) k) =
      if n=l then (m:ℂ)^d else 0 := by
  rw [cyclic_character_sum_candidate,cyclic_lift_sub_divisible_candidate]

theorem cyclic_character_neg_sum_candidate {m d : ℕ} [NeZero m] (u : Lattice d) :
    (∑ k : Grid m d, cyclicCharacter (-u) k) = ∑ k : Grid m d, cyclicCharacter u k := by
  rw [cyclic_character_sum_candidate,cyclic_character_sum_candidate]
  simp

theorem cyclic_joint_phase_candidate {m d : ℕ} [NeZero m] (n k : Grid m d) :
    finiteJointKernel n k = cas (phase 1 (cyclicLift n) (cyclicFrequency k)) := by
  unfold finiteJointKernel phase cyclicLift cyclicFrequency
  simp only [one_mul,Int.cast_natCast,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Full joint Hartley Gram identity. Sum-frequency aliases cancel because
 a²+b²=0; difference frequencies give the diagonal. -/
theorem cyclic_joint_gram_candidate {m d : ℕ} [NeZero m] (n l : Grid m d) :
    (∑ k : Grid m d, (finiteJointKernel n k:ℂ)*(finiteJointKernel l k:ℂ)) =
      if n=l then (m:ℂ)^d else 0 := by
  classical
  let u := cyclicLift n
  let v := cyclicLift l
  have E (k : Grid m d) : (finiteJointKernel n k:ℂ)*(finiteJointKernel l k:ℂ) =
      a*a*cyclicCharacter (u+v) k + a*b*cyclicCharacter (u-v) k +
      b*a*cyclicCharacter (v-u) k + b*b*cyclicCharacter (-(u+v)) k := by
    rw [cyclic_joint_phase_candidate,cyclic_joint_phase_candidate,cas_fourier_kernel,cas_fourier_kernel]
    simp only [cyclicCharacter,sub_eq_add_neg,phase_add_lattice,phase_neg_lattice,fourierKernel_add,u,v]
    ring
  simp_rw [E,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [cyclic_character_neg_sum_candidate]
  have A : (∑ k : Grid m d, cyclicCharacter (u-v) k) = if n=l then (m:ℂ)^d else 0 :=
    cyclic_character_sub_candidate n l
  have B : (∑ k : Grid m d, cyclicCharacter (v-u) k) = if n=l then (m:ℂ)^d else 0 := by
    simpa [eq_comm] using cyclic_character_sub_candidate l n
  rw [A,B]
  have H : a*a+b*b = 0 := coeff_sq_sum
  have J : a*b=1/2 := coeff_prod
  have J' : b*a=1/2 := by rw [mul_comm,coeff_prod]
  rw [J,J']
  linear_combination (∑ k : Grid m d, cyclicCharacter (u+v) k) * H

/-- The one-coordinate Gram follows by transporting the joint result in d=1. -/
theorem cyclic_one_gram_candidate (m : ℕ) [NeZero m] (n l : ZMod m) :
    (∑ k : ZMod m, (cas (2*Real.pi/m*n.val*k.val):ℂ)*
      (cas (2*Real.pi/m*l.val*k.val):ℂ)) = if n=l then (m:ℂ) else 0 := by
  classical
  let e : ZMod m ≃ Grid m 1 :=
    { toFun := fun k _ => k
      invFun := fun k => k 0
      left_inv := fun _ => rfl
      right_inv := fun k => by funext j; fin_cases j; rfl }
  have H := cyclic_joint_gram_candidate (e n) (e l)
  rw [← e.sum_comp] at H
  simpa [e,finiteJointKernel,Fin.sum_univ_one,mul_assoc,Equiv.apply_eq_iff_eq] using H

/-- Product-grid orthogonality of the actual separable kernel. -/
theorem cyclic_sep_gram_candidate {m d : ℕ} [NeZero m] (n l : Grid m d) :
    (∑ k : Grid m d, (finiteSepKernel n k:ℂ)*(finiteSepKernel l k:ℂ)) =
      if n=l then (m:ℂ)^d else 0 := by
  classical
  unfold finiteSepKernel
  push_cast
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum]
  simp_rw [cyclic_one_gram_candidate]
  by_cases H : n=l
  · subst l; simp
  · obtain ⟨j,hj⟩ : ∃ j, n j ≠ l j := by
      by_contra! J; exact H (funext J)
    rw [if_neg H,Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)]

/-- Exact inverse from the unnormalized Gram matrix, on arbitrary finite arrays. -/
theorem finite_inverse_of_gram_candidate {X : Type*} [Fintype X] [Nonempty X]
    (A : X → X → ℝ)
    (hG : ∀ i j, (∑ k, (A i k:ℂ)*(A j k:ℂ)) = if i=j then (Fintype.card X:ℂ) else 0)
    (f : X → ℂ) : finiteInverse A (finiteTransform A f) = f := by
  classical
  funext j
  unfold finiteInverse finiteTransform
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,hG]
  rw [Finset.sum_eq_single j]
  · simp [show (Fintype.card X:ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero] <;> ring
  · intro i hi hij; simp [hij]
  · simp

/-- The manuscript's actual finite inversion target. -/
theorem finiteInversion_v40_candidate : Targets.FiniteInversion := by
  intro m d _ hd f
  haveI : Nonempty (Grid m d) := ⟨0⟩
  constructor
  · apply finite_inverse_of_gram_candidate
    intro i j
    simpa [Fintype.card_pi,ZMod.card] using cyclic_joint_gram_candidate i j
  · apply finite_inverse_of_gram_candidate
    intro i j
    simpa [Fintype.card_pi,ZMod.card] using cyclic_sep_gram_candidate i j

/-- Parseval on the actual finite grid, in normalized squared moments. -/
theorem finite_parseval_of_gram_candidate {X : Type*} [Fintype X] [Nonempty X]
    (A : X → X → ℝ)
    (hG : ∀ i j, (∑ k, (A i k:ℂ)*(A j k:ℂ)) = if i=j then (Fintype.card X:ℂ) else 0)
    (f : X → ℂ) :
    (Fintype.card X:ℝ)⁻¹ * ∑ k, ‖finiteTransform A f k‖^2 = ∑ i, ‖f i‖^2 := by
  classical
  have hc : (Fintype.card X:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hg (i j : X) : (∑ k : X, (((Fintype.card X:ℝ)⁻¹:ℝ):ℂ)*(A i k:ℂ)*
      (starRingEnd ℂ) (A j k:ℂ)) = if i=j then 1 else 0 := by
    simp only [Complex.conj_ofReal,Complex.ofReal_inv,Complex.ofReal_natCast,mul_assoc]
    rw [← Finset.mul_sum,hG]
    split_ifs <;> simp [hc]
  have H := matrix_gram_l2_candidate (fun i k => (A i k:ℂ))
      (fun _ : X => (Fintype.card X:ℝ)⁻¹) hg f
  simp only [weightedPower,Real.rpow_two,one_mul,← Finset.mul_sum] at H
  have E : matrixApply (fun i k => (A i k:ℂ)) f = finiteTransform A f := by
    funext k
    unfold matrixApply finiteTransform
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [E] at H
  exact H

end Hartley
