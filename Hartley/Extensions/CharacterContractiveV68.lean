import Hartley.Extensions.CharacterAtomsV63
import Hartley.Extensions.FourierAlgebraComplete

open scoped ENNReal
namespace Hartley

/-- Powers in the actual convolution algebra, not pointwise multiplication. -/
noncomputable def characterPowerV68 {d : ℕ} (h : ℝ) (hh : 0 < h)
    (x : FourierL1Carrier d) : ℕ → FourierL1Carrier d
  | 0 => physicalL1Unit h hh
  | n+1 => physicalL1Product h hh (characterPowerV68 h hh x n) x

theorem characterPower_norm_v68_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (x : FourierL1Carrier d) (n : ℕ) : ‖characterPowerV68 h hh x n‖ ≤ ‖x‖^n := by
  induction n with
  | zero => simp [characterPowerV68,physicalL1Unit_norm_v48_candidate (d:=d) h hh]
  | succ n ih =>
    rw [characterPowerV68,pow_succ]
    exact (physicalL1Product_norm_candidate h hh _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

theorem characterPower_eval_v68_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (χ : FourierL1Carrier d →L[ℂ] ℂ)
    (hχ : ∀ x y, χ (physicalL1Product h hh x y) = χ x * χ y)
    (hunit : χ (physicalL1Unit h hh) = 1) (x : FourierL1Carrier d) (n : ℕ) :
    χ (characterPowerV68 h hh x n) = (χ x)^n := by
  induction n with
  | zero => simp [characterPowerV68,hunit]
  | succ n ih => rw [characterPowerV68,hχ,ih,pow_succ]

/-- Automatic contractivity of any continuous unital multiplicative
functional. The norm constant is removed by taking convolution powers. -/
theorem character_contractive_v68_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (χ : FourierL1Carrier d →L[ℂ] ℂ)
    (hχ : ∀ x y, χ (physicalL1Product h hh x y) = χ x * χ y)
    (hunit : χ (physicalL1Unit h hh) = 1) : ∀ x, ‖χ x‖ ≤ ‖x‖ := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  by_contra! H
  have Hrat : 1 < ‖χ x‖/‖x‖ := (lt_div_iff₀ hxpos).mpr (by simpa using H)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖χ‖ Hrat
  have B := χ.le_opNorm (characterPowerV68 h hh x n)
  rw [characterPower_eval_v68_candidate h hh χ hχ hunit x n,norm_pow] at B
  have C : ‖χ x‖^n ≤ ‖χ‖*‖x‖^n :=
    B.trans (mul_le_mul_of_nonneg_left (characterPower_norm_v68_candidate h hh x n) (norm_nonneg _))
  rw [div_pow] at hn
  exact (not_lt_of_ge C) ((lt_div_iff₀ (pow_pos hxpos n)).mp hn)

/-- In particular the lattice atoms have modulus one without an assumed
contractivity condition. -/
theorem character_atom_unit_v68_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (χ : FourierL1Carrier d →L[ℂ] ℂ)
    (hχ : ∀ x y, χ (physicalL1Product h hh x y) = χ x * χ y)
    (hunit : χ (physicalL1Unit h hh) = 1) (m : Lattice d) :
    ‖χ (physicalL1Coefficients h hh (delta h m) (delta_shift_mem_candidate h hh m))‖ = 1 :=
  character_atom_unit_v63_candidate h hh χ hχ hunit (character_contractive_v68_candidate h hh χ hχ hunit) m

end Hartley
