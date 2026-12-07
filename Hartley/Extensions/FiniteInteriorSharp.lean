import Hartley.Extensions.FiniteNormBridge
import Hartley.StrictWitness

open MeasureTheory
open scoped BigOperators ENNReal
namespace Hartley

/-! V43: flat-output certificates for sharp finite Hausdorff--Young bounds.
Parseval replaces counting the nonzero output residues. -/

/-- A flat array has every positive moment determined by its squared moment. -/
theorem flat_moment_from_square_candidate {X : Type*} [Fintype X]
    (v : X → ℂ) (B q : ℝ) (hB : 0 < B) (hq : 0 < q)
    (hv : ∀ k, ‖v k‖ = 0 ∨ ‖v k‖ = B) :
    (∑ k, ‖v k‖ ^ q) = B ^ (q-2) * ∑ k, ‖v k‖ ^ (2:ℝ) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rcases hv k with H | H
  · rw [H,Real.zero_rpow hq.ne',Real.zero_rpow (by norm_num : (2:ℝ) ≠ 0),mul_zero]
  · rw [H,← Real.rpow_add hB]
    congr 1; ring

section GenericGramDecidability

attribute [local instance] Classical.propDecidable

/-- Sharp interior ratio from a flat input, flat output and Parseval.
The input has s unit-modulus coefficients and the output height is M*s.
No assumption of the desired norm inequality is needed. -/
theorem flat_HY_ratio_candidate {X : Type*} [Fintype X] [Nonempty X]
    (A : X → X → ℝ) (f : X → ℂ) (M s p q : ℝ)
    (hM : 0 < M) (hs : 0 < s) (hp : 0 < p) (hq : 0 < q)
    (hc : 1/p+1/q=1)
    (hin : ∀ i, ‖f i‖ = 0 ∨ ‖f i‖ = 1)
    (henergy : ∑ i, ‖f i‖ ^ (2:ℝ) = s)
    (hout : ∀ k, ‖finiteTransform A f k‖ = 0 ∨ ‖finiteTransform A f k‖ = M*s)
    (hG : ∀ i j, (∑ k, (A i k:ℂ)*(A j k:ℂ)) = if i=j then (Fintype.card X:ℂ) else 0) :
    (cyclicMoment q (finiteTransform A f))^(1/q) =
      M^(2/p-1) * (∑ i, ‖f i‖^p)^(1/p) := by
  have H := flat_moment_from_square_candidate f 1 p (by norm_num) hp hin
  rw [Real.one_rpow,one_mul,henergy] at H
  have E := flat_moment_from_square_candidate (finiteTransform A f) (M*s) q (mul_pos hM hs) hq hout
  have P := finite_parseval_of_gram_candidate A hG f
  have P' : (Fintype.card X:ℝ)⁻¹ * ∑ k, ‖finiteTransform A f k‖^(2:ℝ) = s := by
    simpa only [Real.rpow_two] using P.trans (by simpa [Real.rpow_two] using henergy)
  have Q : cyclicMoment q (finiteTransform A f) = (M*s)^(q-2)*s := by
    unfold cyclicMoment
    rw [E]; calc
      _ = (M*s)^(q-2)*((Fintype.card X:ℝ)⁻¹ * ∑ k, ‖finiteTransform A f k‖^(2:ℝ)) := by ring
      _ = _ := by rw [P']
  rw [H,Q,Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hM.le hs.le) _) hs.le,
    ← Real.rpow_mul (mul_nonneg hM.le hs.le),Real.mul_rpow hM.le hs.le,
    mul_assoc,← Real.rpow_add hs]
  have ex : (q-2)*(1/q)=2/p-1 := by
    have J : q*(1/q)=1 := by field_simp [hq.ne']
    calc
      _ = q*(1/q)-2*(1/q) := by ring
      _ = _ := by
        rw [J]
        simp only [div_eq_mul_inv, one_mul] at hc ⊢
        linarith
  rw [ex]
  have ey : (2/p-1)+1/q=1/p := by
    simp only [div_eq_mul_inv, one_mul] at hc ⊢
    linarith
  rw [ey]

end GenericGramDecidability

/-- The exact four-step sign change of the Hartley kernel. -/
theorem cas_pi_shift_v43_candidate (x : ℝ) : cas (x+Real.pi) = -cas x := by
  simp [cas,Real.cos_add,Real.sin_add,Real.cos_pi,Real.sin_pi]; ring

theorem cas_nat_pi_shift_v43_candidate (x : ℝ) (n : ℕ) :
    cas (x+(n:ℝ)*Real.pi) = (-1:ℝ)^n * cas x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x+((n+1:ℕ):ℝ)*Real.pi=(x+(n:ℝ)*Real.pi)+Real.pi by push_cast; ring,
      cas_pi_shift_v43_candidate,ih,pow_succ]
    ring

/-- Difference of the two manuscript rows, with the argument an integer grid index.
Reduction modulo four uses the exact sign change, not sampled trigonometry. -/
theorem flat_row_difference_v43_candidate (k : ℕ) :
    |cas (Real.pi*k/4)-cas (5*Real.pi*k/4)| = 0 ∨
    |cas (Real.pi*k/4)-cas (5*Real.pi*k/4)| = 2*Real.sqrt 2 := by
  have E : 5*Real.pi*k/4 = Real.pi*k/4+(k:ℝ)*Real.pi := by ring
  rw [E,cas_nat_pi_shift_v43_candidate]
  rcases Nat.mod_two_eq_zero_or_one k with he | ho
  · have hk : k=2*(k/2) := by omega
    have H : (-1:ℝ)^k=1 := by rw [hk,pow_mul]; norm_num
    simp [H]
  · have hk : k=2*(k/2)+1 := by omega
    have H : (-1:ℝ)^k= -1 := by rw [hk,pow_succ,pow_mul]; norm_num
    rw [H,show cas (Real.pi*k/4)-(-1)*cas (Real.pi*k/4)=2*cas (Real.pi*k/4) by ring,
      abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    rcases Nat.mod_two_eq_zero_or_one (k/2) with h0 | h1
    · right
      have K : k=4*(k/4)+1 := by omega
      have T : (k:ℝ)=4*((k/4:ℕ):ℝ)+1 := by exact_mod_cast K
      rw [show Real.pi*k/4=Real.pi/4+((k/4:ℕ):ℝ)*Real.pi by rw [T]; ring,
        cas_quarter_residue_candidate]
    · left
      have K : k=4*(k/4)+3 := by omega
      have T : (k:ℝ)=4*((k/4:ℕ):ℝ)+3 := by exact_mod_cast K
      rw [show Real.pi*k/4=3*Real.pi/4+((k/4:ℕ):ℝ)*Real.pi by rw [T]; ring,
        cas_nat_pi_shift_v43_candidate]
      have Z : cas (3*Real.pi/4)=0 := by
        rw [show 3*Real.pi/4=Real.pi-Real.pi/4 by ring,cas,Real.cos_pi_sub,Real.sin_pi_sub,
          Real.cos_pi_div_four,Real.sin_pi_div_four]; ring
      simp [Z]

/-- Two distinct signed point masses have squared modulus equal to the sum
of their two indicator functions. -/
private theorem signedTwoPoint_square_v43 {X : Type*} [DecidableEq X]
    (u v n : X) (hn : u ≠ v) :
    ‖(if n = u then (1 : ℂ) else if n = v then -1 else 0)‖ ^ (2 : ℝ) =
      (if n = u then (1 : ℝ) else 0) + (if n = v then 1 else 0) := by
  by_cases hu : n = u
  · have hv : n ≠ v := fun E => hn (hu.symm.trans E)
    simp [hu, hv]
  · by_cases hv : n = v <;> simp [hu, hv]

private theorem signedTwoPoint_sub_v43 {X : Type*} [DecidableEq X]
    (u v n : X) (hn : u ≠ v) :
    (if n = u then (1 : ℂ) else if n = v then -1 else 0) =
      (if n = u then 1 else 0) - (if n = v then 1 else 0) := by
  by_cases hu : n = u
  · have hv : n ≠ v := fun E => hn (hu.symm.trans E)
    simp [hu, hv]
  · by_cases hv : n = v <;> simp [hu, hv]

/-- Actual two-point row witness for the joint kernel in every positive dimension. -/
noncomputable def jointInteriorWitness (l d : ℕ) [NeZero (8*l)] : Grid (8*l) (d+1) → ℂ :=
  fun n => if n=Fin.cons (l : ZMod (8*l)) (fun _ : Fin d => 0) then 1
    else if n=Fin.cons ((5*l:ℕ) : ZMod (8*l)) (fun _ : Fin d => 0) then -1 else 0

theorem jointInterior_indices_ne_candidate (l d : ℕ) [NeZero (8*l)] (hl : 0 < l) :
    Fin.cons (l : ZMod (8*l)) (fun _ : Fin d => (0 : ZMod (8*l))) ≠
    Fin.cons ((5*l:ℕ) : ZMod (8*l)) (fun _ : Fin d => (0 : ZMod (8*l))) := by
  intro E
  have H := congrArg ZMod.val (congrFun E (0 : Fin (d+1)))
  simp only [Fin.cons_zero,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : l<8*l),
    Nat.mod_eq_of_lt (by omega : 5*l<8*l)] at H
  omega

theorem jointInterior_input_candidate (l d : ℕ) [NeZero (8*l)] (hl : 0 < l) :
    (∀ n, ‖jointInteriorWitness l d n‖=0 ∨ ‖jointInteriorWitness l d n‖=1) ∧
    (∑ n, ‖jointInteriorWitness l d n‖^(2:ℝ))=2 := by
  classical
  let u : Grid (8*l) (d+1) := Fin.cons (l : ZMod (8*l)) (fun _ : Fin d => 0)
  let v : Grid (8*l) (d+1) := Fin.cons ((5*l:ℕ) : ZMod (8*l)) (fun _ : Fin d => 0)
  have hn : u≠v := jointInterior_indices_ne_candidate l d hl
  have H (n : Grid (8*l) (d+1)) : ‖jointInteriorWitness l d n‖^(2:ℝ) =
      (if n=u then 1 else 0)+(if n=v then 1 else 0) := by
    simpa only [jointInteriorWitness, u, v] using signedTwoPoint_square_v43 u v n hn
  constructor
  · intro n; unfold jointInteriorWitness; split_ifs <;> simp
  · simp_rw [H, Finset.sum_add_distrib]
    norm_num [Finset.sum_ite_eq']

theorem jointInterior_output_candidate (l d : ℕ) [NeZero (8*l)] (hl : 0 < l)
    (k : Grid (8*l) (d+1)) :
    ‖finiteTransform finiteJointKernel (jointInteriorWitness l d) k‖=0 ∨
    ‖finiteTransform finiteJointKernel (jointInteriorWitness l d) k‖=Real.sqrt 2*2 := by
  classical
  let u : Grid (8*l) (d+1) := Fin.cons (l : ZMod (8*l)) (fun _ : Fin d => 0)
  let v : Grid (8*l) (d+1) := Fin.cons ((5*l:ℕ) : ZMod (8*l)) (fun _ : Fin d => 0)
  have hn : u≠v := jointInterior_indices_ne_candidate l d hl
  have E (n : Grid (8*l) (d+1)) : jointInteriorWitness l d n =
      (if n=u then 1 else 0)-(if n=v then 1 else 0) := by
    simpa only [jointInteriorWitness, u, v] using signedTwoPoint_sub_v43 u v n hn
  have T : finiteTransform finiteJointKernel (jointInteriorWitness l d) k =
      (finiteJointKernel u k:ℂ)-(finiteJointKernel v k:ℂ) := by
    unfold finiteTransform
    simp_rw [E,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul]
    simp
  have U : finiteJointKernel u k = cas (Real.pi*(k 0).val/4) := by
    unfold finiteJointKernel u
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,ZMod.val_zero,Nat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero,
      ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : l<8*l)]
    congr 1
    push_cast
    field_simp [show (l:ℝ)≠0 by exact_mod_cast hl.ne'] <;> ring
  have V : finiteJointKernel v k = cas (5*Real.pi*(k 0).val/4) := by
    unfold finiteJointKernel v
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,ZMod.val_zero,Nat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero,
      ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : 5*l<8*l)]
    congr 1
    push_cast
    field_simp [show (l:ℝ)≠0 by exact_mod_cast hl.ne'] <;> ring
  rw [T,U,V,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,mul_comm (Real.sqrt 2)]
  exact flat_row_difference_v43_candidate (k 0).val

/-- Actual joint-phase attaining ratio, in the real moments of V41. -/
theorem jointInterior_ratio_candidate (l d : ℕ) [NeZero (8*l)] (hl : 0 < l)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) (hc : 1/p+1/q=1) :
    (cyclicMoment q (finiteTransform finiteJointKernel (jointInteriorWitness l d)))^(1/q) =
      (Real.sqrt 2)^(2/p-1) * (∑ n, ‖jointInteriorWitness l d n‖^p)^(1/p) := by
  haveI : Nonempty (Grid (8*l) (d+1)) := ⟨0⟩
  obtain ⟨H,E⟩ := jointInterior_input_candidate l d hl
  exact flat_HY_ratio_candidate finiteJointKernel _ _ 2 p q (by positivity) (by norm_num)
    hp hq hc H E (jointInterior_output_candidate l d hl)
    (fun i j => by by_cases h : i = j <;> simpa [Fintype.card_pi, ZMod.card, h] using cyclic_joint_gram_candidate i j)

/-- One-coordinate signed input, used for the separable tensor witness. -/
noncomputable def interiorCoordinate (l : ℕ) [NeZero (8*l)] (n : ZMod (8*l)) : ℂ :=
  if n=(l:ZMod (8*l)) then 1 else if n=((5*l:ℕ):ZMod (8*l)) then -1 else 0

theorem interiorCoordinate_ne_candidate (l : ℕ) [NeZero (8*l)] (hl : 0<l) :
    (l:ZMod (8*l)) ≠ ((5*l:ℕ):ZMod (8*l)) := by
  intro H
  have E := congrArg ZMod.val H
  simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : l<8*l),
    Nat.mod_eq_of_lt (by omega : 5*l<8*l)] at E
  omega

theorem interiorCoordinate_input_candidate (l : ℕ) [NeZero (8*l)] (hl : 0<l) :
    (∀ n, ‖interiorCoordinate l n‖=0 ∨ ‖interiorCoordinate l n‖=1) ∧
    (∑ n, ‖interiorCoordinate l n‖^(2:ℝ))=2 := by
  classical
  have hn := interiorCoordinate_ne_candidate l hl
  have H (n : ZMod (8*l)) : ‖interiorCoordinate l n‖^(2:ℝ) =
      (if n=(l:ZMod (8*l)) then 1 else 0)+(if n=((5*l:ℕ):ZMod (8*l)) then 1 else 0) := by
    simpa only [interiorCoordinate] using
      signedTwoPoint_square_v43 (l : ZMod (8*l)) ((5*l:ℕ):ZMod (8*l)) n hn
  constructor
  · intro n; unfold interiorCoordinate; split_ifs <;> simp
  · simp_rw [H, Finset.sum_add_distrib]
    norm_num [Finset.sum_ite_eq']

theorem interiorCoordinate_output_candidate (l : ℕ) [NeZero (8*l)] (hl : 0<l)
    (k : ZMod (8*l)) :
    ‖∑ n : ZMod (8*l), interiorCoordinate l n * (cas (2*Real.pi/(8*l:ℕ)*n.val*k.val):ℂ)‖=0 ∨
    ‖∑ n : ZMod (8*l), interiorCoordinate l n * (cas (2*Real.pi/(8*l:ℕ)*n.val*k.val):ℂ)‖=2*Real.sqrt 2 := by
  classical
  have hn := interiorCoordinate_ne_candidate l hl
  have E (n : ZMod (8*l)) : interiorCoordinate l n =
      (if n=(l:ZMod (8*l)) then 1 else 0)-(if n=((5*l:ℕ):ZMod (8*l)) then 1 else 0) := by
    simpa only [interiorCoordinate] using
      signedTwoPoint_sub_v43 (l : ZMod (8*l)) ((5*l:ℕ):ZMod (8*l)) n hn
  simp_rw [E,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : l<8*l),
    ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : 5*l<8*l)]
  have U : 2*Real.pi/(8*l:ℕ)*(l:ℝ)*k.val=Real.pi*k.val/4 := by
    push_cast; field_simp [show (l:ℝ)≠0 by exact_mod_cast hl.ne'] <;> ring
  have V : 2*Real.pi/(8*l:ℕ)*((5*l:ℕ):ℝ)*k.val=5*Real.pi*k.val/4 := by
    push_cast; field_simp [show (l:ℝ)≠0 by exact_mod_cast hl.ne'] <;> ring
  rw [U,V,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact flat_row_difference_v43_candidate k.val

noncomputable def sepInteriorWitness (l d : ℕ) [NeZero (8*l)] : Grid (8*l) d → ℂ :=
  fun n => ∏ j, interiorCoordinate l (n j)

/-- A product of flat nonnegative arrays remains flat. -/
theorem flat_product_v43_candidate {I : Type*} (S : Finset I) (v : I → ℝ) (B : ℝ)
    (hv : ∀ j ∈ S, v j=0 ∨ v j=B) :
    (∏ j ∈ S, v j)=0 ∨ (∏ j ∈ S, v j)=B^S.card := by
  classical
  by_cases H : ∃ j ∈ S, v j=0
  · obtain ⟨j,hj,hz⟩ := H
    exact Or.inl (Finset.prod_eq_zero hj hz)
  · right
    calc
      _ = ∏ j ∈ S, B := by
        apply Finset.prod_congr rfl
        intro j hj
        rcases hv j hj with hz | hB
        · exact False.elim (H ⟨j,hj,hz⟩)
        · exact hB
      _ = _ := by simp

theorem sepInterior_input_candidate (l d : ℕ) [NeZero (8*l)] (hl : 0<l) :
    (∀ n, ‖sepInteriorWitness l d n‖=0 ∨ ‖sepInteriorWitness l d n‖=1) ∧
    (∑ n, ‖sepInteriorWitness l d n‖^(2:ℝ))=(2:ℝ)^d := by
  classical
  obtain ⟨H,E⟩ := interiorCoordinate_input_candidate l hl
  constructor
  · intro n
    unfold sepInteriorWitness
    rw [norm_prod]
    simpa using flat_product_v43_candidate (Finset.univ : Finset (Fin d))
      (fun j => ‖interiorCoordinate l (n j)‖) 1 (fun j _ => H (n j))
  · unfold sepInteriorWitness
    simp_rw [norm_prod, Real.rpow_two, ← Finset.prod_pow]
    have P : (∑ n : Grid (8*l) d, ∏ j : Fin d, ‖interiorCoordinate l (n j)‖ ^ (2 : ℕ)) =
        ∏ j : Fin d, ∑ a : ZMod (8*l), ‖interiorCoordinate l a‖ ^ (2 : ℕ) :=
      (Fintype.prod_sum (fun (_ : Fin d) (a : ZMod (8*l)) =>
        ‖interiorCoordinate l a‖ ^ (2 : ℕ))).symm
    rw [P]
    have E' : (∑ a : ZMod (8*l), ‖interiorCoordinate l a‖ ^ (2 : ℕ)) = 2 := by
      simpa only [Real.rpow_two] using E
    simp only [E', Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem sepInterior_output_candidate (l d : ℕ) [NeZero (8*l)] (hl : 0<l)
    (k : Grid (8*l) d) :
    ‖finiteTransform finiteSepKernel (sepInteriorWitness l d) k‖=0 ∨
    ‖finiteTransform finiteSepKernel (sepInteriorWitness l d) k‖=(Real.sqrt 2)^d*(2:ℝ)^d := by
  classical
  unfold finiteTransform finiteSepKernel sepInteriorWitness
  push_cast
  simp_rw [← Finset.prod_mul_distrib]
  have P : (∑ n : Grid (8*l) d, ∏ j : Fin d, interiorCoordinate l (n j) *
      (cas (2*Real.pi/(8*(l:ℝ))*(n j).val*(k j).val):ℂ)) =
      ∏ j : Fin d, ∑ a : ZMod (8*l), interiorCoordinate l a *
        (cas (2*Real.pi/(8*(l:ℝ))*a.val*(k j).val):ℂ) :=
    (Fintype.prod_sum (fun (j : Fin d) (a : ZMod (8*l)) =>
      interiorCoordinate l a * (cas (2*Real.pi/(8*(l:ℝ))*a.val*(k j).val):ℂ))).symm
  rw [P, norm_prod]
  have H := flat_product_v43_candidate (Finset.univ : Finset (Fin d))
    (fun j => ‖∑ n : ZMod (8*l), interiorCoordinate l n *
      (cas (2*Real.pi/(8*l:ℕ)*n.val*(k j).val):ℂ)‖) (2*Real.sqrt 2)
    (fun j _ => interiorCoordinate_output_candidate l hl (k j))
  simpa [mul_pow,mul_comm (2^d:ℝ)] using H

theorem sepInterior_ratio_candidate (l d : ℕ) [NeZero (8*l)] (hl : 0<l)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) (hc : 1/p+1/q=1) :
    (cyclicMoment q (finiteTransform finiteSepKernel (sepInteriorWitness l d)))^(1/q) =
      ((Real.sqrt 2)^d)^(2/p-1) * (∑ n, ‖sepInteriorWitness l d n‖^p)^(1/p) := by
  haveI : Nonempty (Grid (8*l) d) := ⟨0⟩
  obtain ⟨H,E⟩ := sepInterior_input_candidate l d hl
  exact flat_HY_ratio_candidate finiteSepKernel _ _ ((2:ℝ)^d) p q (by positivity) (by positivity)
    hp hq hc H E (sepInterior_output_candidate l d hl)
    (fun i j => by by_cases h : i = j <;> simpa [Fintype.card_pi, ZMod.card, h] using cyclic_sep_gram_candidate i j)

/-- Convert an attained real-moment bound to the original extended-real supremum. -/
theorem finiteC_attained_interior_candidate {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (A : X → X → ℝ)
    (p : ℝ≥0∞) (hp : 1<p) (hp2 : p<2) (M : ℝ) (hM : 0≤M)
    (hbound : ∀ f : X → ℂ, (cyclicMoment (Targets.conjExp p).toReal (finiteTransform A f))^(1/(Targets.conjExp p).toReal) ≤ M*(∑ i, ‖f i‖^p.toReal)^(1/p.toReal))
    (w : X → ℂ) (hw : w≠0)
    (heq : (cyclicMoment (Targets.conjExp p).toReal (finiteTransform A w))^(1/(Targets.conjExp p).toReal) = M*(∑ i, ‖w i‖^p.toReal)^(1/p.toReal)) :
    Targets.finiteC A p = ENNReal.ofReal M := by
  classical
  let q := Targets.conjExp p
  obtain ⟨hq,hqt,P,Q,_⟩ := interior_conjugate_candidate p hp hp2
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans hp)
  have hpt : p ≠ ⊤ := ne_of_lt (hp2.trans (by norm_num))
  have hq0 : q ≠ 0 := ne_of_gt ((by norm_num : (0:ℝ≥0∞)<2).trans hq)
  have D (f : X → ℂ) (hf : f≠0) : 0 < (∑ i, ‖f i‖^p.toReal)^(1/p.toReal) := by
    obtain ⟨i,hi⟩ : ∃ i, f i≠0 := by
      by_contra! Z; exact hf (funext Z)
    apply Real.rpow_pos_of_pos
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) _).trans_le
      (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i))
  unfold Targets.finiteC
  apply le_antisymm
  · apply iSup_le
    intro f
    rw [finite_probability_real_candidate _ q hq0 hqt,finite_count_real_candidate _ p hp0 hpt]
    apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (D f.val f.property)).ne' ENNReal.ofReal_ne_top).2
    rw [← ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal (hbound f.val)
  · have E := le_iSup (fun f : {f : X → ℂ // f≠0} =>
      eLpNorm (finiteTransform A f.val) q ((Fintype.card X:ℝ≥0∞)⁻¹ • Measure.count) / eLpNorm f.val p Measure.count) ⟨w,hw⟩
    rw [finite_probability_real_candidate _ q hq0 hqt,finite_count_real_candidate _ p hp0 hpt,heq,
      ← ENNReal.ofReal_div_of_pos (D w hw),mul_div_cancel_right₀ _ (D w hw).ne'] at E
    exact E

end Hartley
