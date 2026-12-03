import Hartley.Extensions.CharacterContractiveV68
import Hartley.Extensions.HeatKernelSeries

open scoped BigOperators ENNReal
namespace Hartley

noncomputable def characterAtomV70 {d : ℕ} (h : ℝ) (hh : 0 < h) (m : Lattice d) : FourierL1Carrier d :=
  physicalL1Coefficients h hh (delta h m) (delta_shift_mem_candidate h hh m)

/-- The normalized point masses are literally the unit coordinate vectors. -/
theorem characterAtom_single_v70_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (m : Lattice d) :
    characterAtomV70 h hh m = lp.single 1 m (1:ℂ) := by
  classical
  ext k
  change (h:ℂ)^d * delta h m k = _
  have hz : (h:ℂ)^d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hh.ne')
  by_cases hk : k=m <;> simp [delta,hk,hz,lp.single_apply]

/-- Two lattice characters agreeing on the coordinate basis agree everywhere.
No choice of argument or finite-support truncation is implicit in this step. -/
theorem lattice_character_basis_v70_candidate {d : ℕ} (a b : Lattice d → ℂ)
    (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (ha : ∀ m n, a (m+n) = a m*a n) (hb : ∀ m n, b (m+n) = b m*b n)
    (he : ∀ j : Fin d, a (basisVec j) = b (basisVec j)) : a = b := by
  classical
  let S : AddSubgroup (Lattice d) := {
    carrier := {n | a n = b n}
    zero_mem' := by change a 0 = b 0; rw [ha0,hb0]
    add_mem' := by intro m n hm hn; change a m = b m at hm; change a n = b n at hn
                   change a (m+n) = b (m+n); rw [ha,hb,hm,hn]
    neg_mem' := by
      intro m hm
      change a m = b m at hm
      change a (-m) = b (-m)
      have H := ha m (-m); rw [add_neg_cancel,ha0] at H
      have J := hb m (-m); rw [add_neg_cancel,hb0,← hm] at J
      have nz : a m ≠ 0 := by intro Z; simp [Z] at H
      exact mul_left_cancel₀ nz (H.symm.trans J) }
  funext n
  have D : (∑ j : Fin d, n j • basisVec j) = n := by
    funext k
    simp [Finset.sum_apply,Pi.smul_apply,basisVec,zsmul_eq_mul,smul_eq_mul]
  have hs : ∀ j : Fin d, basisVec j ∈ S := he
  have H : (∑ j : Fin d, n j • basisVec j) ∈ S :=
    S.sum_mem (fun j _ => S.zsmul_mem (hs j) (n j))
  rw [D] at H
  exact H

/-- Classification on all atoms from any coordinate arguments satisfying
 the usual polar formula. The next lemma constructs these arguments. -/
theorem character_atoms_from_basis_v70_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (χ : FourierL1Carrier d →L[ℂ] ℂ)
    (hχ : ∀ x y, χ (physicalL1Product h hh x y) = χ x*χ y)
    (hunit : χ (physicalL1Unit h hh) = 1) (y : Frequency d)
    (hy : ∀ j, χ (characterAtomV70 h hh (basisVec j)) = fourierKernel (h*y j)) :
    ∀ m, χ (characterAtomV70 h hh m) = fourierKernel (phase h m y) := by
  let a := fun m => χ (characterAtomV70 h hh m)
  let b := fun m => fourierKernel (phase h m y)
  have H : a = b := lattice_character_basis_v70_candidate a b
    (by simpa [a,characterAtomV70,physicalL1Unit] using hunit)
    (by simp [b,phase,fourierKernel])
    (fun m n => character_atom_multiplication_v63_candidate h hh χ hχ m n)
    (by intro m n; dsimp [b]; rw [phase_add_lattice,fourierKernel_add])
    (by intro j; dsimp [a,b]; rw [basis_phase_candidate]; exact hy j)
  exact congrFun H

/-- Unit-modulus characters have physical frequencies in the fundamental box. -/
theorem character_frequency_v70_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (χ : FourierL1Carrier d →L[ℂ] ℂ)
    (hχ : ∀ x y, χ (physicalL1Product h hh x y) = χ x*χ y)
    (hunit : χ (physicalL1Unit h hh) = 1) :
    ∃ y : Frequency d, (∀ j, -(Real.pi/h) ≤ y j ∧ y j ≤ Real.pi/h) ∧
      ∀ m, χ (characterAtomV70 h hh m) = fourierKernel (phase h m y) := by
  let z := fun j : Fin d => χ (characterAtomV70 h hh (basisVec j))
  let y : Frequency d := fun j => -Complex.arg (z j)/h
  refine ⟨y,?_,character_atoms_from_basis_v70_candidate h hh χ hχ hunit y ?_⟩
  · intro j
    change -(Real.pi/h) ≤ -Complex.arg (z j)/h ∧ -Complex.arg (z j)/h ≤ Real.pi/h
    constructor
    · rw [← neg_div]; exact (div_le_div_iff_of_pos_right hh).mpr (by linarith [Complex.arg_le_pi (z j)])
    · exact (div_le_div_iff_of_pos_right hh).mpr (by linarith [Complex.neg_pi_lt_arg (z j)])
  · intro j
    change z j = fourierKernel (h*(-Complex.arg (z j)/h))
    rw [show h*(-Complex.arg (z j)/h) = -Complex.arg (z j) by field_simp [hh.ne']; ring]
    have hz : ‖z j‖ = 1 := character_atom_unit_v68_candidate h hh χ hχ hunit (basisVec j)
    unfold fourierKernel
    push_cast
    rw [neg_neg]
    have P : (‖z j‖:ℂ)*Complex.exp ((Complex.arg (z j):ℂ)*Complex.I) = z j := by
      first | exact Complex.norm_mul_exp_arg_mul_I (z j) | exact?
    simpa [hz] using P.symm

/-- The coordinate character determines the continuous functional on all l1,
not just on finitely supported sequences. -/
theorem character_fourier_v70_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (χ : FourierL1Carrier d →L[ℂ] ℂ)
    (hχ : ∀ x y, χ (physicalL1Product h hh x y) = χ x*χ y)
    (hunit : χ (physicalL1Unit h hh) = 1) :
    ∃ y : Frequency d, (∀ j, -(Real.pi/h) ≤ y j ∧ y j ≤ Real.pi/h) ∧
      χ = heatFourierEval h hh y := by
  obtain ⟨y,hy,ha⟩ := character_frequency_v70_candidate h hh χ hχ hunit
  refine ⟨y,hy,?_⟩
  have evalAtom (m : Lattice d) : χ (characterAtomV70 h hh m) = heatFourierEval h hh y (characterAtomV70 h hh m) := by
    change χ (characterAtomV70 h hh m) = fourier h (physicalL1Sequence h (characterAtomV70 h hh m)) y
    rw [characterAtomV70,physicalL1_left_candidate,fourier_delta_shift_candidate h hh]
    exact ha m
  apply lp.ext_continuousLinearMap (by norm_num : (1:ℝ≥0∞) ≠ ⊤)
  intro m
  ext c
  have E : lp.single 1 m c = c • characterAtomV70 h hh m := by
    rw [characterAtom_single_v70_candidate h hh]
    ext k; by_cases hk : k=m <;> simp [lp.single_apply,hk]
  change χ (lp.single 1 m c) = heatFourierEval h hh y (lp.single 1 m c)
  rw [E,map_smul,map_smul,evalAtom]

end Hartley
