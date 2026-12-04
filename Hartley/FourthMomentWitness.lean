import Hartley.HYEndpoints
import Hartley.FourthMoment

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-- The two distinct lattice indices of the manuscript's witness. -/
def witnessPos : Lattice 1 := fun _ => 1
def witnessNeg : Lattice 1 := fun _ => -3

theorem witness_indices_ne : witnessPos ≠ witnessNeg := by
  intro h
  have H := congrFun h (0 : Fin 1)
  norm_num [witnessPos,witnessNeg] at H

noncomputable def fourthWitness : FinSeq 1 :=
  Finsupp.single witnessPos 1 - Finsupp.single witnessNeg (1/8)

theorem fourthWitness_nonzero : fourthWitness ≠ 0 := by
  intro h
  have H := congrArg (fun f : FinSeq 1 => f witnessPos) h
  simp [fourthWitness, witness_indices_ne] at H

theorem fourthWitness_supported (n : Lattice 1) (hn : n ∉ ({witnessPos,witnessNeg} : Finset (Lattice 1))) :
    fourthWitness n = 0 := by
  classical
  have h1 : n ≠ witnessPos := fun h => hn (by simp [h])
  have h2 : n ≠ witnessNeg := fun h => hn (by simp [h])
  simp [fourthWitness,h1,h2]

theorem fourthWitness_transform (y : Frequency 1) :
    jointHartley 1 fourthWitness y = ((cas (y 0) - (1/8)*cas (-3*y 0) : ℝ) : ℂ) := by
  classical
  unfold jointHartley
  simp only [Complex.ofReal_one, one_pow, one_mul]
  rw [tsum_eq_sum (s := ({witnessPos,witnessNeg} : Finset (Lattice 1)))]
  · simp [fourthWitness,Finsupp.single_apply,witness_indices_ne,Ne.symm witness_indices_ne,
      phase,witnessPos,witnessNeg]
    all_goals ring
  · intro n hn; rw [fourthWitness_supported n hn, zero_mul]

/-- Exact fractional power used in the l^(4/3) denominator. -/
theorem eighth_four_thirds : (1/8 : ℝ) ^ (4/3 : ℝ) = 1/16 := by
  calc
    (1/8 : ℝ) ^ (4/3 : ℝ) = ((1/2 : ℝ)^3) ^ (4/3 : ℝ) := by norm_num
    _ = (1/2 : ℝ)^4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (1/2 : ℝ))]
      norm_num [show (3 : ℝ)*(4/3)=4 by norm_num, Real.rpow_natCast]
    _ = 1/16 := by norm_num

-- Use the finite real representation for rational exponents.  In particular,
-- ordinary field normalization is not valid directly on all of ENNReal.
private theorem witnessExponent : (4/3 : ℝ≥0∞) = ENNReal.ofReal (4/3 : ℝ) := by
  simpa only [ENNReal.ofReal_ofNat] using
    (ENNReal.ofReal_div_of_pos (x := (4 : ℝ)) (by norm_num : (0 : ℝ) < 3)).symm

private theorem witnessExponent_ge_one : (1 : ℝ≥0∞) ≤ 4/3 := by
  calc
    1 = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (4/3 : ℝ) := ENNReal.ofReal_le_ofReal (by norm_num)
    _ = 4/3 := witnessExponent.symm

private theorem witnessExponent_le_two : (4/3 : ℝ≥0∞) ≤ 2 := by
  calc
    4/3 = ENNReal.ofReal (4/3 : ℝ) := witnessExponent
    _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by norm_num)
    _ = 2 := ENNReal.ofReal_ofNat 2

private theorem witnessConjugate : Targets.conjExp (4/3) = 4 := by
  unfold Targets.conjExp
  calc
    _ = (ENNReal.ofReal (1 - (4/3 : ℝ)⁻¹))⁻¹ := by
      rw [ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ (4/3 : ℝ)⁻¹),
        ENNReal.ofReal_one, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4/3),
        ← witnessExponent]
    _ = ENNReal.ofReal ((1 - (4/3 : ℝ)⁻¹)⁻¹) :=
      (ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 - (4/3 : ℝ)⁻¹)).symm
    _ = ENNReal.ofReal 4 := congrArg ENNReal.ofReal (by norm_num)
    _ = 4 := ENNReal.ofReal_ofNat 4

/-- The fourth power of the actual lattice norm, not an independent scalar input. -/
theorem fourthWitness_seq_norm : (seqNorm 1 (4/3) fourthWitness)^4 = ENNReal.ofReal (4913/4096) := by
  classical
  rw [seqNorm_finite_real ({witnessPos,witnessNeg} : Finset (Lattice 1)) _ _
    (by norm_num) (by rw [witnessExponent]; exact ENNReal.ofReal_ne_top) fourthWitness_supported]
  have hp : ((4/3 : ℝ≥0∞).toReal) = (4/3 : ℝ) := by norm_num
  rw [hp]
  have H : (∑ x ∈ ({witnessPos,witnessNeg} : Finset (Lattice 1)),
      ‖fourthWitness x‖ ^ (4/3 : ℝ)) = (17/16 : ℝ) := by
    rw [Finset.sum_insert (by simp [witness_indices_ne]), Finset.sum_singleton]
    simp [fourthWitness,witness_indices_ne,Ne.symm witness_indices_ne,norm_neg]
    norm_num
    rw [eighth_four_thirds]
    norm_num
  rw [H, ← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (17/16 : ℝ))]
  norm_num [show (1/(4/3 : ℝ))*4 = 3 by norm_num, Real.rpow_natCast]

/-- The fourth power of the true frequency norm, using the circle marginal and
orthogonality calculation from V19. -/
theorem fourthWitness_freq_norm : (freqNorm 1 4 (jointHartley 1 fourthWitness))^4 = ENNReal.ofReal (15107/8192) := by
  let F := jointHartley 1 fourthWitness
  let G : ℝ → ℝ := fun t => cas t - (1/8)*cas (-3*t)
  letI : IsFiniteMeasure (freqMeasure 1 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  obtain ⟨hc,M,hM⟩ := charPoly_continuous_bounded (charPoly_joint fourthWitness)
  have hM0 : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0)
  have H : (∫ y, ‖F y‖ ^ (4 : ℝ) ∂freqMeasure 1 1) = 15107/8192 := by
    have E : (fun y : Frequency 1 => ‖F y‖ ^ (4 : ℝ)) = fun y => (G (y 0))^4 := by
      funext y
      rw [show F y = (G (y 0) : ℂ) by exact fourthWitness_transform y,
        Complex.norm_real, Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← abs_pow]
      exact abs_of_nonneg (by positivity)
    rw [E]
    have hcG : Continuous (fun t : ℝ => G t ^ (4 : ℕ)) := by
      unfold G cas
      fun_prop
    have Hmap := integral_map (μ := freqMeasure 1 1)
      (measurable_pi_apply (0 : Fin 1)).aemeasurable hcG.aestronglyMeasurable
    rw [freqMeasure_eval (0 : Fin 1)] at Hmap
    refine Hmap.symm.trans ?_
    have I := twoPoint_fourth_integral (1/8 : ℝ)
    change (∫ t, (((G t)^(4 : ℕ) : ℝ) : ℂ) ∂circleInterval) = _ at I
    rw [integral_complex_ofReal] at I
    have J := congrArg Complex.re I
    norm_num at J ⊢
    exact J
  change (eLpNorm F 4 (freqMeasure 1 1))^4 = _
  rw [bounded_eLpNorm_formula F hc M hM0 hM 4 (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat]
  rw [H, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num [ENNReal.rpow_one]

/-- Connect the exact perturbation calculation to the actual supremum C. -/
theorem improved_four_thirds_candidate : Targets.ImprovedFourThirds := by
  unfold Targets.ImprovedFourThirds
  have H := le_iSup (fun v : {f : FinSeq 1 // f ≠ 0} =>
    freqNorm 1 (Targets.conjExp (4/3)) (jointHartley 1 v.val) / seqNorm 1 (4/3) v.val)
    ⟨fourthWitness,fourthWitness_nonzero⟩
  change freqNorm 1 (Targets.conjExp (4/3)) (jointHartley 1 fourthWitness) / seqNorm 1 (4/3) fourthWitness ≤
    Targets.C (@jointHartley 1) 1 (4/3) at H
  rw [witnessConjugate] at H
  have H4 := pow_le_pow_left' H 4
  have Hdiv (x y : ℝ≥0∞) : (x / y) ^ (4 : ℕ) = x ^ (4 : ℕ) / y ^ (4 : ℕ) := by
    simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
  rw [Hdiv, fourthWitness_freq_norm, fourthWitness_seq_norm] at H4
  have E : ENNReal.ofReal (15107/8192) / ENNReal.ofReal (4913/4096) = (15107/9826 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_div_of_pos (by norm_num : 0 < (4913/4096 : ℝ))]
    calc
      _ = ENNReal.ofReal (15107/9826 : ℝ) := congrArg ENNReal.ofReal (by norm_num)
      _ = _ := by
        simpa only [ENNReal.ofReal_ofNat] using
          (ENNReal.ofReal_div_of_pos (x := (15107 : ℝ)) (by norm_num : (0 : ℝ) < 9826))
  rwa [E] at H4

/-- Multidimensional joint bound, using the complete dimension-identity candidate. -/
theorem improved_four_thirds_joint_candidate (d : ℕ) (h : ℝ) (hd : 0 < d) (hh : 0 < h) :
    (15107/9826 : ℝ≥0∞) ≤ (Targets.C (@jointHartley d) h (4/3))^4 := by
  rw [joint_dimension_all_candidate d h (4/3) hd hh witnessExponent_ge_one witnessExponent_le_two]
  exact improved_four_thirds_candidate

end Hartley
