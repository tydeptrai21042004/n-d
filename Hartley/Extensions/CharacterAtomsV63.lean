import Hartley.Extensions.AlgebraClosureV56
import Hartley.Extensions.CollisionV62

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-- Contractive multiplicative functionals on the actual weighted convolution
algebra take unit-modulus values on normalized lattice point masses. -/
theorem character_atom_unit_v63_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (χ : FourierL1Carrier d →L[ℂ] ℂ)
    (hχ : ∀ x y, χ (physicalL1Product h hh x y) = χ x * χ y)
    (hunit : χ (physicalL1Unit h hh) = 1)
    (hbound : ∀ x, ‖χ x‖ ≤ ‖x‖) (m : Lattice d) :
    ‖χ (physicalL1Coefficients h hh (delta h m) (delta_shift_mem_candidate h hh m))‖ = 1 := by
  let D (n : Lattice d) := physicalL1Coefficients h hh (delta h n) (delta_shift_mem_candidate h hh n)
  have hn (n : Lattice d) : ‖D n‖ = 1 := by
    have E : D n = (⟨fun k => if k=n then 1 else 0, by
      apply memℓp_gen
      apply summable_of_ne_finset_zero (s:={n})
      intro k hk; simp [show k ≠ n by simpa using hk]⟩ : FourierL1Carrier d) := by
      ext k
      have hz : (h:ℂ)^d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hh.ne')
      change (h:ℂ)^d * delta h n k = _
      by_cases hk : k=n <;> simp [delta,hk,hz]
    rw [E]
    have H := lp.norm_rpow_eq_tsum (p := (1:ℝ≥0∞)) (by norm_num)
      (⟨fun k => if k=n then (1:ℂ) else 0, by
        apply memℓp_gen
        apply summable_of_ne_finset_zero (s:={n})
        intro k hk; simp [show k ≠ n by simpa using hk]⟩ : FourierL1Carrier d)
    simp only [ENNReal.toReal_one,Real.rpow_one] at H
    rw [H,tsum_eq_single n]
    · simp
    · intro k hk; simp [hk]
  have hprod : physicalL1Product h hh (D m) (D (-m)) = physicalL1Unit h hh := by
    apply physicalL1Sequence_injective_candidate h hh
    rw [physicalL1Product_sequence_candidate]
    simp only [D,physicalL1_left_candidate,physicalL1Unit]
    rw [physicalL1_left_candidate,convF_delta_pair_candidate h hh,add_neg_cancel]
  have hp : ‖χ (D m)‖ * ‖χ (D (-m))‖ = 1 := by
    rw [← norm_mul,← hχ,hprod,hunit,norm_one]
  have H := hbound (D m)
  have J := hbound (D (-m))
  rw [hn] at H J
  change ‖χ (D m)‖ = 1
  apply le_antisymm H
  calc
    1 = ‖χ (D m)‖ * ‖χ (D (-m))‖ := hp.symm
    _ ≤ ‖χ (D m)‖ * 1 := mul_le_mul_of_nonneg_left J (norm_nonneg _)
    _ = _ := mul_one _

/-- The character values on atoms already form an additive-lattice group
character; no choice of phase or Wiener sufficiency is assumed. -/
theorem character_atom_multiplication_v63_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (χ : FourierL1Carrier d →L[ℂ] ℂ)
    (hχ : ∀ x y, χ (physicalL1Product h hh x y) = χ x * χ y)
    (m n : Lattice d) :
    χ (physicalL1Coefficients h hh (delta h (m+n)) (delta_shift_mem_candidate h hh (m+n))) =
    χ (physicalL1Coefficients h hh (delta h m) (delta_shift_mem_candidate h hh m)) *
    χ (physicalL1Coefficients h hh (delta h n) (delta_shift_mem_candidate h hh n)) := by
  rw [← hχ]
  congr 1
  apply physicalL1Sequence_injective_candidate h hh
  rw [physicalL1Product_sequence_candidate]
  simp only [physicalL1_left_candidate]
  exact (convF_delta_pair_candidate h hh m n).symm

end Hartley
