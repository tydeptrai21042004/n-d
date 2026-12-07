import Hartley.Extensions.FiniteInteriorSharp
import Hartley.HYMainComplete

open MeasureTheory
open scoped BigOperators ENNReal
namespace Hartley

/-- Real form of the manuscript's beta. -/
theorem finite_beta_real_v44_candidate (p : ℝ≥0∞) :
    Targets.beta p = (2:ℝ)^(1/p.toReal-1/2) := by
  simp [Targets.beta, Targets.reciprocal, ENNReal.toReal_inv, one_div]

theorem finite_sqrt_power_v44_candidate (d : ℕ) (p : ℝ) :
    ((Real.sqrt 2)^d)^(2/p-1) = ((2:ℝ)^(1/p-1/2))^d := by
  rw [← Real.rpow_natCast (Real.sqrt 2) d,
    ← Real.rpow_mul (Real.sqrt_nonneg _), mul_comm (d:ℝ),
    Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_natCast,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    show (1/2:ℝ)*(2/p-1)=1/p-1/2 by ring]

/-- Actual finiteC equalities for the interior exponents, with no sharpness
assumption. The nonzero witnesses are obtained from their positive energy. -/
theorem finiteC_interior_grid_v44_candidate (l d : ℕ) [NeZero (8*l)]
    (hl : 0<l) (p : ℝ≥0∞) (hp : 1<p) (hp2 : p<2) :
    letI : MeasurableSpace (Grid (8*l) (d+1)) := ⊤
    Targets.finiteC (finiteJointKernel (m := 8*l) (d := d+1)) p = ENNReal.ofReal (Targets.beta p) ∧
    Targets.finiteC (finiteSepKernel (m := 8*l) (d := d+1)) p = ENNReal.ofReal ((Targets.beta p)^(d+1)) := by
  classical
  letI : MeasurableSpace (Grid (8*l) (d+1)) := ⊤
  haveI : Nonempty (Grid (8*l) (d+1)) := ⟨0⟩
  letI : MeasurableSingletonClass (Grid (8*l) (d+1)) := ⟨fun _ => by trivial⟩
  let q := Targets.conjExp p
  obtain ⟨hq,hqt,P,Q,E⟩ := interior_conjugate_candidate p hp hp2
  have P2 : p.toReal ≤ 2 := by
    have H : p.toReal ≤ (2:ℝ≥0∞).toReal :=
      ENNReal.toReal_mono (by norm_num) hp2.le
    simpa using H
  have hc : 1/p.toReal+1/q.toReal=1 := by
    simpa [Targets.reciprocal, ENNReal.toReal_inv, one_div, q] using reciprocal_conjugate_sum p hp.le
  have he : (q.toReal-1)*p.toReal=q.toReal := by
    have H := (div_eq_iff (show p.toReal≠0 by linarith)).mp E
    exact H.symm
  have hj : jointInteriorWitness l d ≠ 0 := by
    intro H
    have J := (jointInterior_input_candidate l d hl).2
    rw [H] at J
    norm_num [Real.rpow_two] at J
  have hs : sepInteriorWitness l (d+1) ≠ 0 := by
    intro H
    have J := (sepInterior_input_candidate l (d+1) hl).2
    rw [H] at J
    have Z : (∑ n : Grid (8*l) (d+1), ‖(0 : Grid (8*l) (d+1) → ℂ) n‖^(2:ℝ))=0 := by simp [Real.rpow_two]
    rw [Z] at J
    exact (pow_pos (by norm_num : (0:ℝ)<2) (d+1)).ne' J.symm
  rw [finite_beta_real_v44_candidate]
  constructor
  · refine finiteC_attained_interior_candidate _ p hp hp2 _ (by positivity) ?_ (jointInteriorWitness l d) hj ?_
    · intro f
      exact finiteJoint_HY_upper_v41_candidate (8*l) (d+1) p.toReal q.toReal P P2 (by linarith) he f
    · have H := jointInterior_ratio_candidate l d hl p.toReal q.toReal (by linarith) (by linarith) hc
      rw [show (Real.sqrt 2)^(2/p.toReal-1)=(2:ℝ)^(1/p.toReal-1/2) by
        simpa using finite_sqrt_power_v44_candidate 1 p.toReal] at H
      exact H
  · refine finiteC_attained_interior_candidate _ p hp hp2 _ (by positivity) ?_ (sepInteriorWitness l (d+1)) hs ?_
    · intro f
      exact finiteSep_HY_upper_v41_candidate (8*l) (d+1) p.toReal q.toReal P P2 (by linarith) he f
    · have H := sepInterior_ratio_candidate l (d+1) hl p.toReal q.toReal (by linarith) (by linarith) hc
      rw [finite_sqrt_power_v44_candidate] at H
      exact H

/-- Original forward sharpness specification, including both endpoints. -/
theorem finiteSharp_v44_candidate : Targets.FiniteSharp := by
  intro m d hm p hdiv hd hp hp2
  obtain ⟨l,rfl⟩ := hdiv
  have hl : 0<l := by
    by_contra! H
    have E : l=0 := by omega
    have hn : 8*l≠0 := NeZero.ne _
    simp [E] at hn
  cases d with
  | zero => omega
  | succ d =>
    rcases eq_or_lt_of_le hp with H | H
    · subst p
      have E : Targets.beta 1 = Real.sqrt 2 := by
        rw [finite_beta_real_v44_candidate, Real.sqrt_eq_rpow]
        norm_num
      rw [E]
      exact finiteC_one_grid_candidate l d hl
    · rcases eq_or_lt_of_le hp2 with J | J
      · subst p
        have E : Targets.beta 2 = 1 := by norm_num [finite_beta_real_v44_candidate]
        rw [E,one_pow,ENNReal.ofReal_one]
        exact finiteC_two_grid_candidate (8*l) (d+1)
      · exact finiteC_interior_grid_v44_candidate l d hl p H J

/-- Expanded manuscript target: both forward and both inverse sharp constants. -/
def Targets.FiniteSharpAll : Prop := ∀ (m d : ℕ) [NeZero m] (p : ℝ≥0∞),
    8 ∣ m → 0<d → 1≤p → p≤2 →
    letI : MeasurableSpace (Grid m d) := ⊤
    Targets.finiteC (finiteJointKernel (m := m) (d := d)) p = ENNReal.ofReal (Targets.beta p) ∧
    Targets.finiteC (finiteSepKernel (m := m) (d := d)) p = ENNReal.ofReal ((Targets.beta p)^d) ∧
    Targets.finiteInverseC (finiteJointKernel (m := m) (d := d)) p = ENNReal.ofReal (Targets.beta p) ∧
    Targets.finiteInverseC (finiteSepKernel (m := m) (d := d)) p = ENNReal.ofReal ((Targets.beta p)^d)

theorem finiteSharpAll_v44_candidate : Targets.FiniteSharpAll := by
  intro m d hm p hdiv hd hp hp2
  obtain ⟨H,S⟩ := finiteSharp_v44_candidate m d p hdiv hd hp hp2
  obtain ⟨I,J⟩ := finite_grid_inverseC_eq_candidate m d p hp
  exact ⟨H,S,I.trans H,J.trans S⟩

end Hartley
