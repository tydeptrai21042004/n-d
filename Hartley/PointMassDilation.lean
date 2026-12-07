import Hartley.HYMainComplete

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace Hartley

/-- Integer multiplication on the covering space. Character averages
are invariant because a nonzero integer kills no nonzero lattice mode. -/
def integerDilate {d : ℕ} (k : ℤ) (y : Frequency d) : Frequency d := fun j => (k:ℝ)*y j

theorem integerDilate_continuous_candidate {d : ℕ} (k : ℤ) :
    Continuous (integerDilate (d := d) k) := by unfold integerDilate; fun_prop

theorem phase_integerDilate_candidate {d : ℕ} (k : ℤ) (n : Lattice d) (y : Frequency d) :
    phase 1 n (integerDilate k y) = phase 1 (fun j => k*n j) y := by
  unfold phase integerDilate
  push_cast
  simp only [one_mul]
  apply Finset.sum_congr rfl
  intro j hj; ring

theorem charPoly_dilate_integral_candidate {d : ℕ} {P : Frequency d → ℂ}
    (hP : CharacterPolynomial d P) (k : ℤ) (hk : k ≠ 0) :
    (∫ y, P (integerDilate k y) ∂freqMeasure d 1) = ∫ y, P y ∂freqMeasure d 1 := by
  letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  have ib (F : Frequency d → ℂ) (hF : CharacterPolynomial d F) : Integrable F (freqMeasure d 1) := by
    obtain ⟨hc,M,hM⟩ := charPoly_continuous_bounded hF
    exact Integrable.of_bound hc.aestronglyMeasurable M (Eventually.of_forall hM)
  have ic (F : Frequency d → ℂ) (hF : CharacterPolynomial d F) :
      Integrable (fun y => F (integerDilate k y)) (freqMeasure d 1) := by
    obtain ⟨hc,M,hM⟩ := charPoly_continuous_bounded hF
    exact Integrable.of_bound (hc.comp (integerDilate_continuous_candidate k)).aestronglyMeasurable M
      (Eventually.of_forall (fun y => hM _))
  induction hP with
  | zero => simp
  | term n c =>
    have hz : (fun j => k*n j : Lattice d) = 0 ↔ n = 0 := by
      constructor
      · intro H; funext j
        have H' := congrFun H j
        exact (mul_eq_zero.mp (show k*n j = 0 from H')).resolve_left hk
      · intro H; subst n; funext j; change k * 0 = 0; exact mul_zero k
    simp_rw [phase_integerDilate_candidate, integral_const_mul, freq_character_integral, hz]
  | add hG hH ihG ihH =>
    rw [integral_add (ic _ hG) (ic _ hH),integral_add (ib _ hG) (ib _ hH),ihG,ihH]

/-- Uniform approximation transfers the exact character averages to the
actual bounded continuous function (not a finite sample approximation). -/
theorem uniform_dilate_integral_candidate {d : ℕ} (F : Frequency d → ℂ)
    (hc : Continuous F) (M : ℝ) (hb : ∀ y, ‖F y‖ ≤ M)
    (ha : UniformCharacterApprox F) (k : ℤ) (hk : k ≠ 0) :
    (∫ y, F (integerDilate k y) ∂freqMeasure d 1) = ∫ y, F y ∂freqMeasure d 1 := by
  letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  have iF := Integrable.of_bound (μ := freqMeasure d 1) hc.aestronglyMeasurable M (Eventually.of_forall hb)
  have cFc : Continuous (fun y => F (integerDilate k y)) :=
    hc.comp (integerDilate_continuous_candidate k)
  have iFc : Integrable (fun y => F (integerDilate k y)) (freqMeasure d 1) :=
    Integrable.of_bound cFc.aestronglyMeasurable M
      (Eventually.of_forall (fun y => hb (integerDilate k y)))
  apply eq_of_dist_eq_zero
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨P,hP,hclose⟩ := ha (ε/3) (by positivity)
  obtain ⟨cP,L,hL⟩ := charPoly_continuous_bounded hP
  have iP := Integrable.of_bound (μ := freqMeasure d 1) cP.aestronglyMeasurable L (Eventually.of_forall hL)
  have cPc : Continuous (fun y => P (integerDilate k y)) :=
    cP.comp (integerDilate_continuous_candidate k)
  have iPc : Integrable (fun y => P (integerDilate k y)) (freqMeasure d 1) :=
    Integrable.of_bound cPc.aestronglyMeasurable L
      (Eventually.of_forall (fun y => hL (integerDilate k y)))
  have A : ‖(∫ y, F (integerDilate k y) ∂freqMeasure d 1) - (∫ y, P (integerDilate k y) ∂freqMeasure d 1)‖ ≤ ε/3 := by
    rw [← integral_sub iFc iPc]
    simpa [Measure.real,freqMeasure_mass_one] using
      (norm_integral_le_of_norm_le_const (μ := freqMeasure d 1)
        (f := fun y => F (integerDilate k y)-P (integerDilate k y))
        (Eventually.of_forall (fun y => hclose (integerDilate k y))))
  have B : ‖(∫ y, F y ∂freqMeasure d 1) - (∫ y, P y ∂freqMeasure d 1)‖ ≤ ε/3 := by
    rw [← integral_sub iF iP]
    simpa [Measure.real,freqMeasure_mass_one] using
      (norm_integral_le_of_norm_le_const (μ := freqMeasure d 1) (f := fun y => F y-P y) (Eventually.of_forall hclose))
  rw [charPoly_dilate_integral_candidate hP k hk] at A
  rw [dist_eq_norm,zero_add]
  calc
    _ = ‖((∫ y, F (integerDilate k y) ∂freqMeasure d 1)-(∫ y, P y ∂freqMeasure d 1))-
      ((∫ y, F y ∂freqMeasure d 1)-(∫ y, P y ∂freqMeasure d 1))‖ := by congr 1; ring
    _ ≤ _ := norm_sub_le _ _
    _ ≤ ε := by linarith

/-- All positive finite norm exponents are invariant under integer dilation
of a trigonometric polynomial. -/
theorem charPoly_dilate_norm_candidate {d : ℕ} {F : Frequency d → ℂ}
    (hF : CharacterPolynomial d F) (k : ℤ) (hk : k ≠ 0) (q : ℝ≥0∞) (hq : q ≠ 0) (ht : q ≠ ⊤) :
    freqNorm 1 q (fun y => F (integerDilate k y)) = freqNorm 1 q F := by
  letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  obtain ⟨hc,M,hM⟩ := charPoly_continuous_bounded hF
  have hM0 := (norm_nonneg (F 0)).trans (hM 0)
  have Q := ENNReal.toReal_pos hq ht
  let G : Frequency d → ℂ := fun y => (Real.rpow (Complex.normSq (F y)) (q.toReal/2) : ℂ)
  have E (y : Frequency d) : G y = (‖F y‖^q.toReal : ℝ) := by
    unfold G
    congr 1
    rw [← Complex.sq_norm]
    change (‖F y‖ ^ (2 : ℕ)) ^ (q.toReal / 2) = ‖F y‖ ^ q.toReal
    calc
      _ = ‖F y‖ ^ ((2 : ℝ) * (q.toReal / 2)) :=
        (Real.rpow_natCast_mul (norm_nonneg (F y)) 2 (q.toReal / 2)).symm
      _ = _ := by rw [show (2 : ℝ) * (q.toReal / 2) = q.toReal by ring]
  have cG : Continuous G := Complex.continuous_ofReal.comp
    ((Real.continuous_rpow_const (by positivity)).comp (Complex.continuous_normSq.comp hc))
  have hG (y : Frequency d) : ‖G y‖ ≤ M^q.toReal := by
    rw [E,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hM y) Q.le
  have H := uniform_dilate_integral_candidate G cG _ hG (charPoly_normPower_approx hF q.toReal Q) k hk
  simp_rw [E, integral_complex_ofReal] at H
  have H' := congrArg Complex.re H
  simp only [Complex.ofReal_re] at H'
  unfold freqNorm
  have cFc : Continuous (fun y => F (integerDilate k y)) :=
    hc.comp (integerDilate_continuous_candidate k)
  rw [bounded_eLpNorm_formula (fun y => F (integerDilate k y)) cFc M hM0
      (fun y => hM (integerDilate k y)) q hq ht,
    bounded_eLpNorm_formula F hc M hM0 hM q hq ht, H']

/-- Norm ratio at every nonzero lattice point, not just the witness at +1. -/
theorem hartley_nonzero_unit_ratio_candidate (m : Lattice 1) (hm : m ≠ 0)
    (p : ℝ≥0∞) (hp : 1 < p) (hp2 : p < 2) :
    freqNorm 1 (Targets.conjExp p) (jointHartley 1 (Finsupp.single m 1)) /
      seqNorm 1 p (Finsupp.single m 1) = Targets.kappaIntegral p := by
  obtain ⟨hq,ht,_,_,_⟩ := interior_conjugate_candidate p hp hp2
  have hk : m 0 ≠ 0 := by
    intro E; apply hm; funext j; fin_cases j; exact E
  have H : jointHartley 1 (Finsupp.single m 1) = fun y => jointHartley 1 (perturbWitness 0) (integerDilate (m 0) y) := by
    funext y
    rw [perturbWitness_zero,joint_unit_transform,joint_unit_transform]
    congr 2
    simp [phase,witnessPos,integerDilate]
  rw [unit_point_norm p (ne_of_gt (zero_lt_one.trans hp)),div_one,H,
    charPoly_dilate_norm_candidate (charPoly_joint (perturbWitness 0)) (m 0) hk _
      (ne_of_gt ((zero_le (2 : ℝ≥0∞)).trans_lt hq)) ht,← kappa_point_candidate p hp hp2]

end Hartley
