import Hartley.AbsoluteInversion
import Hartley.StrictSeparation

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-- Finite-support preservation for any reflection involution. This makes
it legitimate to apply the supremum C, which is defined only on c00. -/
noncomputable def mixFinsuppCandidate {d : ℕ} (r : Lattice d → Lattice d)
    (hr : Function.Involutive r) (f : FinSeq d) : FinSeq d := by
  classical
  refine (⟨f.support ∪ f.support.image r, mix r f, ?_⟩ : SupportedInput (Lattice d)).toFinsupp
  intro n hn
  have H : n ∉ f.support ∧ n ∉ f.support.image r := by simpa using hn
  have J : r n ∉ f.support := by
    intro he
    exact H.2 (Finset.mem_image.mpr ⟨r n,he,hr n⟩)
  simp [mix,Finsupp.notMem_support_iff.mp H.1,Finsupp.notMem_support_iff.mp J]

theorem mixFinsupp_apply_candidate {d : ℕ} (r : Lattice d → Lattice d)
    (hr : Function.Involutive r) (f : FinSeq d) :
    (mixFinsuppCandidate r hr f : Seq d) = mix r f := by
  funext n
  exact supported_toFinsupp_apply _ _

noncomputable def tensorPhiFinsuppCandidate {d : ℕ} (f : FinSeq d) : FinSeq d :=
  (List.ofFn (fun j : Fin d => j)).foldl (fun g j => mixFinsuppCandidate (flip j) (flip_involutive j) g) f

theorem tensorPhiFinsupp_apply_candidate {d : ℕ} (f : FinSeq d) :
    (tensorPhiFinsuppCandidate f : Seq d) = tensorPhi f := by
  unfold tensorPhiFinsuppCandidate tensorPhi
  generalize (List.ofFn (fun j : Fin d => j)) = l
  induction l generalizing f with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    rw [ih,mixFinsupp_apply_candidate]

/-- Exact Fourier point norm at h=1, all positive range exponents. -/
theorem fourier_unit_point_freq_candidate {d : ℕ} (m : Lattice d) (q : ℝ≥0∞) (hq : q ≠ 0) :
    freqNorm 1 q (fourier 1 (Finsupp.single m (1:ℂ))) = 1 := by
  classical
  let F : Frequency d → ℂ := fourier 1 (Finsupp.single m 1)
  have E (y : Frequency d) : F y = fourierKernel (phase 1 m y) := by
    unfold F fourier
    simp only [Complex.ofReal_one,one_pow,one_mul]
    rw [tsum_eq_single m]
    · simp
    · intro n hn; simp [Ne.symm hn]
  have H (y : Frequency d) : ‖F y‖ = 1 := by rw [E,fourierKernel_norm]
  have hc : Continuous F := by
    rw [show F = fun y => fourierKernel (phase 1 m y) from funext E]
    exact fourierKernel_continuous.comp (phase_continuous 1 m)
  by_cases ht : q = ⊤
  · subst q
    apply le_antisymm
    · unfold freqNorm
      rw [eLpNorm_exponent_top]
      apply eLpNormEssSup_le_of_ae_enorm_bound
      exact Filter.Eventually.of_forall (fun y => by rw [← ofReal_norm_eq_enorm,H]; simp)
    · have hz : (0 : Frequency d) ∈ box d 1 := by constructor <;> intro j <;> simp [Real.pi_pos.le]
      have J := freq_top_ge_closed_box F hc 0 hz
      rw [H,ENNReal.ofReal_one] at J
      exact J
  · letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
    unfold freqNorm
    rw [bounded_eLpNorm_formula F hc 1 zero_le_one (fun y => (H y).le) q hq ht]
    simp only [H,Real.one_rpow,integral_const,Measure.real,freqMeasure_mass_one,ENNReal.toReal_one,smul_eq_mul,one_mul,ENNReal.ofReal_one,ENNReal.one_rpow]

/-- Fourier lower optimal constant, for all admissible exponents and h.
The interior upper bound is the remaining interpolation obligation. -/
theorem fourier_C_lower_all_candidate (d : ℕ) (h : ℝ) (hh : 0 < h) (hd : 0 < d)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp2 : p ≤ 2) : 1 ≤ Targets.C (@fourier d) h p := by
  classical
  rw [(scaling_candidate d h p hd hh hp hp2).1]
  let f : FinSeq d := Finsupp.single 0 1
  have hf : f ≠ 0 := by intro E; have J := congrArg (fun g : FinSeq d => g 0) E; simp [f] at J
  have hq : Targets.conjExp p ≠ 0 := by
    unfold Targets.conjExp
    exact ENNReal.inv_ne_zero.mpr (ne_of_lt (tsub_le_self.trans_lt ENNReal.one_lt_top))
  have L := le_iSup (fun g : {g : FinSeq d // g ≠ 0} => freqNorm 1 (Targets.conjExp p) (fourier 1 g.val) / seqNorm 1 p g.val) ⟨f,hf⟩
  change freqNorm 1 (Targets.conjExp p) (fourier 1 f) / seqNorm 1 p f ≤ _ at L
  rw [fourier_unit_point_freq_candidate 0 _ hq,unit_point_norm p (ne_of_gt (zero_lt_one.trans_le hp)) 0,div_one] at L
  exact L

/-- A uniform bound on the genuine Fourier c00 domain follows from its
sharp supremum, including the zero input. -/
theorem fourier_bound_from_C_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞)
    (hp : p ≠ 0) (f : FinSeq d) (H : Targets.C (@fourier d) h p ≤ 1) :
    freqNorm h (Targets.conjExp p) (fourier h f) ≤ seqNorm h p f := by
  classical
  by_cases hf : f = 0
  · subst f
    change freqNorm h (Targets.conjExp p) (fourier h (0 : Seq d)) ≤
      seqNorm h p (0 : Seq d)
    have hz : fourier h (0 : Seq d) = 0 := by
      funext y
      simp [fourier]
    rw [hz]
    simp [freqNorm, seqNorm]
  · have h0 : (f : Seq d) ≠ 0 := by intro E; apply hf; ext n; exact congrFun E n
    have L := le_iSup (fun g : {g : FinSeq d // g ≠ 0} => freqNorm h (Targets.conjExp p) (fourier h g.val)/seqNorm h p g.val) ⟨f,hf⟩
    have J := L.trans H
    have K := (ENNReal.div_le_iff (seqNorm_ne_zero_of_ne_zero h hh p hp f h0) (finsupp_seqMem h hh p hp f).2.ne).mp J
    simpa using K

/-- Transport the Fourier HY upper bound through the exact reflection
operators. The Fourier interpolation premise is explicit. -/
theorem hartley_upper_from_fourier_candidate (d : ℕ) (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (H : Targets.C (@fourier d) h p ≤ 1) :
    Targets.C (@jointHartley d) h p ≤ reflectionBound p ∧
    Targets.C (@sepHartley d) h p ≤ (reflectionBound p)^d := by
  classical
  have hp0 := ne_of_gt (zero_lt_one.trans_le hp)
  have U (f : FinSeq d) := operatorRepresentation_candidate d h f hh (finsupp_seqMem h hh 1 one_ne_zero f)
  constructor <;> unfold Targets.C <;> apply iSup_le <;> intro f
  · have L := fourier_bound_from_C_candidate h hh p hp0 (mixFinsuppCandidate Neg.neg neg_neg f.val) H
    rw [mixFinsupp_apply_candidate,show mix Neg.neg (f.val : Seq d) = phi f.val by rfl,← (U f.val).1] at L
    have B := L.trans (reflection_upper_all_candidate h hh p hp0 f.val).1
    have h0 : (f.val : Seq d) ≠ 0 := by intro E; apply f.property; ext n; exact congrFun E n
    exact (ENNReal.div_le_iff (seqNorm_ne_zero_of_ne_zero h hh p hp0 f.val h0) (finsupp_seqMem h hh p hp0 f.val).2.ne).2 B
  · have L := fourier_bound_from_C_candidate h hh p hp0 (tensorPhiFinsuppCandidate f.val) H
    rw [tensorPhiFinsupp_apply_candidate,← (U f.val).2] at L
    have B := L.trans (reflection_upper_all_candidate h hh p hp0 f.val).2.2.1
    have h0 : (f.val : Seq d) ≠ 0 := by intro E; apply f.property; ext n; exact congrFun E n
    exact (ENNReal.div_le_iff (seqNorm_ne_zero_of_ne_zero h hh p hp0 f.val h0) (finsupp_seqMem h hh p hp0 f.val).2.ne).2 B

/-- Strict separation is now reduced to the single, independently stated
Fourier Hausdorff–Young interpolation theorem. No finiteness hypothesis is
silently assumed. -/
theorem strict_separation_from_fourier_candidate (H : Targets.FourierHY) : Targets.StrictSeparation := by
  apply strict_separation_from_finite_candidate
  intro p hp hp2
  have U := (hartley_upper_from_fourier_candidate 1 1 (by norm_num) p hp.le
    (H 1 1 p (by norm_num) (by norm_num) hp.le hp2.le).le).1
  exact ne_of_lt (U.trans_lt (lt_top_iff_ne_top.mpr (reflectionBound_finite_candidate p)))

end Hartley
