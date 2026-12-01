import Hartley.YoungExtension

open scoped BigOperators ENNReal
open MeasureTheory
namespace Hartley

/-- The counting-measure norm of the unit point mass, including infinity. -/
theorem unit_point_norm {d : ℕ} (p : ℝ≥0∞) (hp : p ≠ 0) (m : Lattice d) :
    seqNorm 1 p (Finsupp.single m (1 : ℂ)) = 1 := by
  classical
  rw [seqNorm_one_count]
  by_cases ht : p = ⊤
  · subst p
    rw [count_norm_top]
    apply le_antisymm
    · apply iSup_le
      intro x
      by_cases hx : x = m
      · subst x; simp
      · simp [Finsupp.single_apply, hx, Ne.symm hx]
    · calc
        1 = ‖(Finsupp.single m (1 : ℂ)) m‖ₑ := by simp
        _ ≤ ⨆ x, ‖(Finsupp.single m (1 : ℂ)) x‖ₑ := le_iSup _ m
  · rw [count_norm_supported {m} (Finsupp.single m (1 : ℂ)) p hp ht]
    · simp
    · intro x hx
      have H : x ≠ m := by simpa using hx
      simp [Finsupp.single_apply, H, Ne.symm H]

/-- Ordinary convolution of two unit point masses, from the original series. -/
theorem convF_unit_points {d : ℕ} (x y : Lattice d) :
    convF 1 (Finsupp.single x (1 : ℂ)) (Finsupp.single y (1 : ℂ)) =
      (Finsupp.single (x+y) (1 : ℂ) : Seq d) := by
  classical
  funext n
  unfold convF
  simp only [Complex.ofReal_one, one_pow, one_mul]
  rw [tsum_eq_sum (s := {x})]
  · simp only [Finset.sum_singleton, Finsupp.single_eq_same, one_mul]
    by_cases hn : n = x+y
    · subst n
      have E : x+y-x=y := by abel
      simp [E]
    · have E : n-x ≠ y := by
        intro h
        apply hn
        calc
          n = (n-x)+x := by abel
          _ = x+y := by rw [h]; abel
      simp [Finsupp.single_apply, E, Ne.symm E, hn, Ne.symm hn]
  · intro m hm
    have H : m ≠ x := by simpa using hm
    simp [Finsupp.single_apply, H, Ne.symm H]

/-- Sharp lower bound of the actual finite-support Fourier Young constant.
The upper bound is a separate obligation. -/
theorem K_F_lower_one {d : ℕ} (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞)
    (ha : Targets.YoungAdmissible p q r) : 1 ≤ Targets.K (@convF d) h p q r := by
  rw [K_weight_invariant (@convF d) h hh p q r ha (convF_scale h)]
  have hp : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.1)
  have hq : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.2.1)
  have hr : r ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.2.2.1)
  let f : FinSeq d := Finsupp.single 0 1
  have hf : f ≠ 0 := by
    intro H
    have E := congrArg (fun g : FinSeq d => g 0) H
    simpa [f] using E
  let F : {g : FinSeq d // g ≠ 0} := ⟨f,hf⟩
  have H : seqNorm 1 r (convF 1 f f) / (seqNorm 1 p f * seqNorm 1 q f) = 1 := by
    change seqNorm 1 r (convF 1 (Finsupp.single 0 1) (Finsupp.single 0 1)) / _ = 1
    rw [convF_unit_points, unit_point_norm r hr, unit_point_norm p hp, unit_point_norm q hq]
    simp
  apply le_trans H.symm.le
  unfold Targets.K
  exact (le_iSup (fun g : {g : FinSeq d // g ≠ 0} =>
    seqNorm 1 r (convF 1 f g.val) / (seqNorm 1 p f * seqNorm 1 q g.val)) F).trans
    (le_iSup (fun g : {g : FinSeq d // g ≠ 0} => ⨆ k : {k : FinSeq d // k ≠ 0},
      seqNorm 1 r (convF 1 g.val k.val) / (seqNorm 1 p g.val * seqNorm 1 q k.val)) F)

theorem KFull_F_lower_one {d : ℕ} (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞)
    (ha : Targets.YoungAdmissible p q r) : 1 ≤ Targets.KFull (@convF d) h p q r := by
  rw [signed_KFull_eq_K _ fourierCoeff h hh p q r ha (convF_eq_signed h)]
  exact K_F_lower_one h hh p q r ha

end Hartley
