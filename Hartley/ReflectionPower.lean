import Hartley.StrictSeparation
import Mathlib.Analysis.MeanInequalitiesPow

open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Hartley

/-- The sharp finite-exponent estimate follows from the two-entry energy
identity and the elementary power-mean inequalities, not interpolation. -/
theorem two_power_concave_bound_candidate (x y : ℝ≥0∞) (t : ℝ)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    x^t + y^t ≤ (2:ℝ≥0∞)^(1-t) * (x+y)^t := by
  have H := ENNReal.rpow_add_le_mul_rpow_add_rpow (x^t) (y^t)
    (show 1 ≤ 1/t by (apply (le_div_iff₀ ht).2; simpa using ht1))
  have E : t*(1/t)=1 := by field_simp [ht.ne']
  simp only [← ENNReal.rpow_mul, E, ENNReal.rpow_one] at H
  have H' := ENNReal.rpow_le_rpow H ht.le
  rw [← ENNReal.rpow_mul, show (1/t)*t=1 by field_simp [ht.ne'], ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ ht.le, ← ENNReal.rpow_mul,
    show (1/t-1)*t=1-t by field_simp [ht.ne']] at H'
  exact H'

/-- For two pairs of equal energy the power-moment distortion has a sharp
constant. This handles both sides of p=2 with t=p/2. -/
theorem pair_power_bound_candidate (A B C D : ℝ≥0∞) (t : ℝ) (ht : 0 < t)
    (he : A+B=C+D) :
    A^t+B^t ≤ (2:ℝ≥0∞)^|1-t| * (C^t+D^t) := by
  by_cases h : t ≤ 1
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (two_power_concave_bound_candidate A B t ht h).trans (by
      rw [he]
      exact mul_le_mul_left' (ENNReal.rpow_add_le_add_rpow C D ht.le h) _)
  · have h' : 1 ≤ t := le_of_lt (lt_of_not_ge h)
    rw [abs_of_nonpos (sub_nonpos.mpr h'), neg_sub]
    exact (ENNReal.add_rpow_le_rpow_add A B h').trans (by
      rw [he]; exact ENNReal.rpow_add_le_mul_rpow_add_rpow C D h')

/-- The squared extended norms of the two outputs sum to the input energy. -/
theorem mix_pair_energy_enorm_candidate (x y : ℂ) :
    (‖a*x+b*y‖ₑ : ℝ≥0∞)^(2:ℝ) + (‖a*y+b*x‖ₑ : ℝ≥0∞)^(2:ℝ) =
      (‖x‖ₑ : ℝ≥0∞)^(2:ℝ) + (‖y‖ₑ : ℝ≥0∞)^(2:ℝ) := by
  simp only [enorm_rpow_two, ← ENNReal.ofReal_add (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)]
  rw [pair_mix_energy]

theorem mix_pair_power_candidate (x y : ℂ) (p : ℝ) (hp : 0 < p) :
    (‖a*x+b*y‖ₑ : ℝ≥0∞)^p + (‖a*y+b*x‖ₑ : ℝ≥0∞)^p ≤
      (2:ℝ≥0∞)^|1-p/2| * ((‖x‖ₑ : ℝ≥0∞)^p + (‖y‖ₑ : ℝ≥0∞)^p) := by
  have H := pair_power_bound_candidate _ _ _ _ (p/2) (by positivity)
    (mix_pair_energy_enorm_candidate x y)
  simp only [← ENNReal.rpow_mul, show (2:ℝ)*(p/2)=p by ring] at H
  exact H

/-- The same pair bound applies to the inverse, which exchanges the outputs
of the forward pair. -/
theorem unmix_pair_power_candidate (x y : ℂ) (p : ℝ) (hp : 0 < p) :
    (‖b*x+a*y‖ₑ : ℝ≥0∞)^p + (‖b*y+a*x‖ₑ : ℝ≥0∞)^p ≤
      (2:ℝ≥0∞)^|1-p/2| * ((‖x‖ₑ : ℝ≥0∞)^p + (‖y‖ₑ : ℝ≥0∞)^p) := by
  rw [add_comm (b*x) (a*y), add_comm (b*y) (a*x),
    add_comm (‖a*y+b*x‖ₑ ^ p) (‖a*x+b*y‖ₑ ^ p)]
  exact mix_pair_power_candidate x y p hp

/-- Sum a pairwise moment estimate over any involution, including fixed
points. No selection of orbit representatives or finiteness assumption. -/
theorem orbit_moment_bound_candidate {X : Type*} (r : X → X) (hr : Function.Involutive r)
    (A B : X → ℝ≥0∞) (c : ℝ≥0∞)
    (H : ∀ x, A x + A (r x) ≤ c*(B x+B (r x))) :
    (∑' x, A x) ≤ c*(∑' x, B x) := by
  have E := ENNReal.tsum_le_tsum H
  have hA : (∑' x, A (r x)) = ∑' x, A x :=
    (involutionEquiv r hr).tsum_eq A
  have hB : (∑' x, B (r x)) = ∑' x, B x :=
    (involutionEquiv r hr).tsum_eq B
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_add, hA, hB] at E
  have F : (2:ℝ≥0∞)*(∑' x,A x) ≤ 2*(c*(∑' x,B x)) := by
    simpa only [two_mul, mul_add] using E
  exact (ENNReal.mul_le_mul_left (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).mp F

noncomputable def reflectionBound (p : ℝ≥0∞) : ℝ≥0∞ :=
  (2:ℝ≥0∞)^|Targets.reciprocal p-1/2|

theorem reflectionBound_finite_candidate (p : ℝ≥0∞) : reflectionBound p ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (abs_nonneg _) (by norm_num)

theorem reflectionBound_nonzero_candidate (p : ℝ≥0∞) : reflectionBound p ≠ 0 :=
  ne_of_gt (ENNReal.rpow_pos (by norm_num) (by norm_num))

theorem reflectionBound_real_candidate (p : ℝ≥0∞) :
    reflectionBound p = ENNReal.ofReal (Real.rpow 2 |Targets.reciprocal p-1/2|) := by
  unfold reflectionBound
  have E := ENNReal.ofReal_rpow_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))
    (abs_nonneg (Targets.reciprocal p - 1/2))
  rw [ENNReal.ofReal_ofNat] at E
  exact E

/-- Lift the pairwise moment bound to the actual weighted lattice norm. -/
theorem reflection_norm_from_moments_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) (hp : p ≠ 0) (ht : p ≠ ⊤) (f g : Seq d)
    (H : (∑' n, (‖g n‖ₑ : ℝ≥0∞)^p.toReal) ≤
      (2:ℝ≥0∞)^|1-p.toReal/2| * (∑' n, (‖f n‖ₑ : ℝ≥0∞)^p.toReal)) :
    seqNorm h p g ≤ reflectionBound p * seqNorm h p f := by
  have P := ENNReal.toReal_pos hp ht
  have J := ENNReal.rpow_le_rpow H (show 0 ≤ 1/p.toReal by positivity)
  have E : |1 - p.toReal / 2| * (1 / p.toReal) =
      |Targets.reciprocal p - 1/2| := by
    have hscalar : (1 - p.toReal / 2) * (1 / p.toReal) =
        Targets.reciprocal p - 1/2 := by
      simp only [Targets.reciprocal, ENNReal.toReal_inv, one_div]
      calc
        _ = p.toReal⁻¹ - (p.toReal * p.toReal⁻¹) * (2 : ℝ)⁻¹ := by ring
        _ = _ := by rw [mul_inv_cancel₀ P.ne', one_mul]
    calc
      _ = |(1 - p.toReal / 2) * (1 / p.toReal)| := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ 1/p.toReal by positivity)]
      _ = _ := congrArg abs hscalar
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,E] at J
  change _ ≤ reflectionBound p * _ at J
  rw [lattice_norm_finite h g p hp ht hh,lattice_norm_finite h f p hp ht hh]
  exact (mul_le_mul_left' J _).trans_eq (by ac_rfl)

theorem mix_norm_finite_candidate {d : ℕ} (r : Lattice d → Lattice d)
    (hr : Function.Involutive r) (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞)
    (hp : p ≠ 0) (ht : p ≠ ⊤) (f : Seq d) :
    seqNorm h p (mix r f) ≤ reflectionBound p * seqNorm h p f := by
  apply reflection_norm_from_moments_candidate h hh p hp ht f
  apply orbit_moment_bound_candidate r hr
  intro n
  simpa only [mix,hr n] using mix_pair_power_candidate (f n) (f (r n)) p.toReal (ENNReal.toReal_pos hp ht)

theorem unmix_norm_finite_candidate {d : ℕ} (r : Lattice d → Lattice d)
    (hr : Function.Involutive r) (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞)
    (hp : p ≠ 0) (ht : p ≠ ⊤) (f : Seq d) :
    seqNorm h p (unmix r f) ≤ reflectionBound p * seqNorm h p f := by
  apply reflection_norm_from_moments_candidate h hh p hp ht f
  apply orbit_moment_bound_candidate r hr
  intro n
  simpa only [unmix,hr n] using unmix_pair_power_candidate (f n) (f (r n)) p.toReal (ENNReal.toReal_pos hp ht)

theorem reflection_coeff_norm_candidate : ‖a‖ = Real.sqrt 2/2 ∧ ‖b‖ = Real.sqrt 2/2 := by
  have ha : ‖a‖^2 = 1/2 := by rw [Complex.sq_norm]; norm_num [Complex.normSq_apply,a]
  have hb : ‖b‖^2 = 1/2 := by rw [Complex.sq_norm]; norm_num [Complex.normSq_apply,b]
  have H : (Real.sqrt 2/2)^2 = 1/2 := by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
  exact ⟨by nlinarith [norm_nonneg a, Real.sqrt_nonneg 2],by nlinarith [norm_nonneg b, Real.sqrt_nonneg 2]⟩

theorem reflectionBound_top_candidate : reflectionBound ⊤ = ENNReal.ofReal (Real.sqrt 2) := by
  rw [reflectionBound_real_candidate, Real.sqrt_eq_rpow]
  norm_num [Targets.reciprocal]

/-- Infinity is treated using pointwise suprema, not a limiting finite-p
argument. The generic coefficient order covers forward and inverse. -/
theorem mix_top_generic_candidate {d : ℕ} (r : Lattice d → Lattice d)
    (h : ℝ) (hh : 0 < h) (f : Seq d) (u v : ℂ)
    (hu : ‖u‖ = Real.sqrt 2/2) (hv : ‖v‖ = Real.sqrt 2/2) :
    seqNorm h ⊤ (fun n => u*f n+v*f (r n)) ≤ reflectionBound ⊤ * seqNorm h ⊤ f := by
  rw [lattice_norm_top h hh, lattice_norm_top h hh, reflectionBound_top_candidate]
  let M : ℝ≥0∞ := ⨆ n, ‖f n‖ₑ
  apply iSup_le
  intro n
  calc
    ‖u*f n+v*f (r n)‖ₑ ≤ ‖u*f n‖ₑ+‖v*f (r n)‖ₑ := enorm_add_le _ _
    _ ≤ ENNReal.ofReal (Real.sqrt 2/2)*M+ENNReal.ofReal (Real.sqrt 2/2)*M := by
      rw [enorm_mul,enorm_mul,← ofReal_norm_eq_enorm u,← ofReal_norm_eq_enorm v,hu,hv]
      exact add_le_add (mul_le_mul_left' (le_iSup (fun n => ‖f n‖ₑ) n) _)
        (mul_le_mul_left' (le_iSup (fun n => ‖f n‖ₑ) (r n)) _)
    _ = _ := by
      rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),
        show Real.sqrt 2/2+Real.sqrt 2/2=Real.sqrt 2 by ring]

theorem mix_norm_all_candidate {d : ℕ} (r : Lattice d → Lattice d) (hr : Function.Involutive r)
    (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞) (hp : p ≠ 0) (f : Seq d) :
    seqNorm h p (mix r f) ≤ reflectionBound p * seqNorm h p f := by
  by_cases ht : p = ⊤
  · subst p
    exact mix_top_generic_candidate r h hh f a b reflection_coeff_norm_candidate.1 reflection_coeff_norm_candidate.2
  · exact mix_norm_finite_candidate r hr h hh p hp ht f

theorem unmix_norm_all_candidate {d : ℕ} (r : Lattice d → Lattice d) (hr : Function.Involutive r)
    (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞) (hp : p ≠ 0) (f : Seq d) :
    seqNorm h p (unmix r f) ≤ reflectionBound p * seqNorm h p f := by
  by_cases ht : p = ⊤
  · subst p
    exact mix_top_generic_candidate r h hh f b a reflection_coeff_norm_candidate.2 reflection_coeff_norm_candidate.1
  · exact unmix_norm_finite_candidate r hr h hh p hp ht f

theorem fold_norm_bound_candidate {d : ℕ} (A : Fin d → Seq d → Seq d)
    (h : ℝ) (p : ℝ≥0∞) (B : ℝ≥0∞)
    (H : ∀ j f, seqNorm h p (A j f) ≤ B*seqNorm h p f)
    (l : List (Fin d)) (f : Seq d) :
    seqNorm h p (l.foldl (fun g j => A j g) f) ≤ B^l.length*seqNorm h p f := by
  induction l generalizing f with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldl_cons,List.length_cons,pow_succ]
    exact (ih (A j f)).trans ((mul_le_mul_left' (H j f) _).trans_eq (by ac_rfl))

theorem reflection_upper_all_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) (hp : p ≠ 0) (f : Seq d) :
    seqNorm h p (phi f) ≤ reflectionBound p*seqNorm h p f ∧
    seqNorm h p (phiInv f) ≤ reflectionBound p*seqNorm h p f ∧
    seqNorm h p (tensorPhi f) ≤ (reflectionBound p)^d*seqNorm h p f ∧
    seqNorm h p (tensorPhiInv f) ≤ (reflectionBound p)^d*seqNorm h p f := by
  refine ⟨mix_norm_all_candidate Neg.neg neg_neg h hh p hp f,
    unmix_norm_all_candidate Neg.neg neg_neg h hh p hp f,?_,?_⟩
  · simpa [tensorPhi] using fold_norm_bound_candidate (fun j => mix (flip j)) h p (reflectionBound p)
      (fun j g => mix_norm_all_candidate _ (flip_involutive j) h hh p hp g) (List.ofFn (fun j : Fin d => j)) f
  · simpa [tensorPhiInv] using fold_norm_bound_candidate (fun j => unmix (flip j)) h p (reflectionBound p)
      (fun j g => unmix_norm_all_candidate _ (flip_involutive j) h hh p hp g) (List.ofFn (fun j : Fin d => j)).reverse f

/-- Turn a norm inequality into membership, with the bound known finite. -/
theorem reflection_mem_of_bound_candidate {d : ℕ} (h : ℝ) (p : ℝ≥0∞)
    (f g : Seq d) (B : ℝ≥0∞) (hB : B ≠ ⊤) (hf : SeqMem h p f)
    (H : seqNorm h p g ≤ B*seqNorm h p f) : SeqMem h p g := by
  exact ⟨(measurable_of_countable g).aestronglyMeasurable,
    H.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hB) hf.2)⟩

/-- Actual supremum upper bound, not just estimates on finite supports. -/
theorem phiNorm_upper_candidate {d : ℕ} (A : Seq d → Seq d) (h : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) (hp : p ≠ 0) (B : ℝ≥0∞)
    (H : ∀ f, seqNorm h p (A f) ≤ B*seqNorm h p f) : Targets.PhiNorm A h p ≤ B := by
  unfold Targets.PhiNorm
  apply iSup_le
  intro f
  exact (ENNReal.div_le_iff (seqNorm_ne_zero_of_ne_zero h hh p hp f.val f.property.1) f.property.2.2.ne).2 (H f.val)

end Hartley
