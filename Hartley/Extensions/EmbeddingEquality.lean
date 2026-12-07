import Hartley.FourierHYExtension

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-- A nonnegative summable moment has a uniform gap below its total mass
when it has two different positive entries. No maximum-attainment premise. -/
theorem two_positive_moment_gap_candidate {X : Type*} (u : X → ℝ≥0∞)
    (hS : (∑' x, u x) < ⊤) (a b : X) (hab : a ≠ b)
    (ha : 0 < u a) (hb : 0 < u b) :
    ∃ B : ℝ≥0∞, B < (∑' x, u x) ∧ ∀ x, u x ≤ B := by
  classical
  let S := ∑' x, u x
  let c := min (u a) (u b)
  have hc : 0 < c := lt_min ha hb
  have hcS : c ≤ S := (min_le_left _ _).trans (ENNReal.le_tsum a)
  have hgap (x : X) : u x + c ≤ S := by
    have H (y : X) (hxy : x ≠ y) : u x + u y ≤ S := by
      simpa [Finset.sum_insert, hxy] using (ENNReal.sum_le_tsum ({x,y} : Finset X) : (∑ z ∈ ({x,y} : Finset X), u z) ≤ S)
    by_cases hx : x = a
    · subst x
      exact (add_le_add_left (min_le_right _ _) _).trans (H b hab)
    · exact (add_le_add_left (min_le_left _ _) _).trans (H a hx)
  have E : S-c+c = S := tsub_add_cancel_of_le hcS
  have hcfin : c ≠ ⊤ := (hcS.trans_lt hS).ne
  refine ⟨S-c, ?_, ?_⟩
  · apply lt_of_le_of_ne tsub_le_self
    intro he
    rw [he] at E
    exact (ne_of_lt (ENNReal.lt_add_right hS.ne hc.ne')) E.symm
  · intro x
    apply ENNReal.le_of_add_le_add_right hcfin
    rw [E]
    exact hgap x

/-- Strict monotonicity of counting-space norms for sequences with two
nonzero coefficients. The finite p hypothesis follows from p<q. -/
theorem counting_embedding_strict_candidate {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] (f : X → ℂ) (p q : ℝ≥0∞)
    (hp : p ≠ 0) (hpq : p < q) (hf : eLpNorm f p Measure.count < ⊤)
    (a b : X) (hab : a ≠ b) (ha : f a ≠ 0) (hb : f b ≠ 0) :
    eLpNorm f q Measure.count < eLpNorm f p Measure.count := by
  have hpt : p ≠ ⊤ := ne_of_lt (hpq.trans_le le_top)
  have P := ENNReal.toReal_pos hp hpt
  let A := eLpNorm f p Measure.count
  let u : X → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ p.toReal
  have E : (∑' x, u x) = A ^ p.toReal := by
    unfold A u
    rw [count_norm_formula f p hp hpt (count_aeStronglyMeasurable f), ← ENNReal.rpow_mul]
    rw [show (1/p.toReal)*p.toReal=1 by field_simp [P.ne'], ENNReal.rpow_one]
  have hS : (∑' x, u x) < ⊤ := by
    rw [E]
    exact (ENNReal.rpow_ne_top_of_nonneg P.le hf.ne).lt_top
  have upos (x : X) (hx : f x ≠ 0) : 0 < u x := by
    unfold u
    exact ENNReal.rpow_pos (by simpa using norm_pos_iff.mpr hx) (by simp)
  obtain ⟨B,hB,hcap⟩ := two_positive_moment_gap_candidate u hS a b hab (upos a ha) (upos b hb)
  let M := B ^ (1/p.toReal)
  have hM : M < A := by
    have H := (ENNReal.rpow_lt_rpow_iff (by positivity : 0 < 1/p.toReal)).2 hB
    rw [E, ← ENNReal.rpow_mul, show p.toReal*(1/p.toReal)=1 by field_simp [P.ne'], ENNReal.rpow_one] at H
    exact H
  have hm (x : X) : ‖f x‖ₑ ≤ M := by
    unfold M
    rw [one_div]
    exact (ENNReal.le_rpow_inv_iff P).2 (hcap x)
  by_cases hqt : q = ⊤
  · rw [hqt,count_norm_top]
    exact (iSup_le hm).trans_lt hM
  have hq : q ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hp).trans hpq)
  have Q := ENNReal.toReal_pos hq hqt
  have D : 0 < q.toReal-p.toReal := sub_pos.mpr (by
    exact (ENNReal.toReal_lt_toReal hpt hqt).2 hpq)
  have hA0 : A ≠ 0 := by
    intro H
    have J := counting_coordinate_le f p hp a
    rw [show eLpNorm f p Measure.count = A from rfl,H] at J
    exact ha (by simpa using (le_antisymm J bot_le : ‖f a‖ₑ = 0))
  have hAP0 : A ^ p.toReal ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hf.ne).ne'
  have hAPt : A ^ p.toReal ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg P.le hf.ne
  have H : (∑' x, ‖f x‖ₑ ^ q.toReal) < A ^ q.toReal := calc
    _ ≤ ∑' x, u x * M ^ (q.toReal-p.toReal) := by
      apply ENNReal.tsum_le_tsum
      intro x
      unfold u
      calc
        ‖f x‖ₑ ^ q.toReal = ‖f x‖ₑ ^ p.toReal * ‖f x‖ₑ ^ (q.toReal-p.toReal) := by
          rw [← ENNReal.rpow_add_of_nonneg p.toReal (q.toReal - p.toReal) P.le D.le, show p.toReal+(q.toReal-p.toReal)=q.toReal by ring]
        _ ≤ _ := mul_le_mul_left' (ENNReal.rpow_le_rpow (hm x) D.le) _
    _ = A ^ p.toReal * M ^ (q.toReal-p.toReal) := by rw [ENNReal.tsum_mul_right,E]
    _ < A ^ p.toReal * A ^ (q.toReal-p.toReal) := ENNReal.mul_lt_mul_left' hAP0 hAPt ((ENNReal.rpow_lt_rpow_iff D).2 hM)
    _ = _ := by rw [← ENNReal.rpow_add_of_nonneg p.toReal (q.toReal - p.toReal) P.le D.le, show p.toReal+(q.toReal-p.toReal)=q.toReal by ring]
  rw [count_norm_formula f q hq hqt (count_aeStronglyMeasurable f)]
  have J := (ENNReal.rpow_lt_rpow_iff (by positivity : 0 < 1/q.toReal)).2 H
  rw [← ENNReal.rpow_mul, show q.toReal*(1/q.toReal)=1 by field_simp [Q.ne'],ENNReal.rpow_one] at J
  exact J

/-- The natural ENNReal weight is exactly the printed physical h-power. -/
theorem embedding_physical_factor_candidate (d : ℕ) (h : ℝ) (hh : 0 < h) (p q : ℝ≥0∞) :
    (ENNReal.ofReal (h^d)) ^ (Targets.reciprocal q-Targets.reciprocal p) =
      ENNReal.ofReal (Real.rpow h (-(d:ℝ)*(Targets.reciprocal p-Targets.reciprocal q))) := by
  rw [ENNReal.ofReal_rpow_of_pos (pow_pos hh d), ← Real.rpow_natCast, ← Real.rpow_mul hh.le]
  congr 2; ring

/-- Single-site scalar witnesses attain the bound at every positive exponent. -/
theorem embedding_delta_equality_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p q : ℝ≥0∞) (hp : p ≠ 0) (hpq : p ≤ q) (z : ℂ) (m : Lattice d) :
    seqNorm h q (fun n => z * delta h m n) =
      (ENNReal.ofReal (h^d)) ^ (Targets.reciprocal q-Targets.reciprocal p) *
        seqNorm h p (fun n => z * delta h m n) := by
  classical
  have E : (fun n => z * delta h m n) = fun n => (z*((h:ℂ)^d)⁻¹)*(Finsupp.single m (1:ℂ)) n := by
    funext n
    by_cases hn : n = m
    · subst n
      simp [delta]
    · simp [delta, hn]
  have hq := ne_of_gt ((pos_iff_ne_zero.mpr hp).trans_le hpq)
  have hw : ENNReal.ofReal (h^d) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hh d)).ne'
  rw [E,seqNorm_scalar,seqNorm_scalar,weighted_unit_point_norm h hh q hq,weighted_unit_point_norm h hh p hp]
  have H : (ENNReal.ofReal (h^d)) ^ (Targets.reciprocal q-Targets.reciprocal p) *
      (ENNReal.ofReal (h^d)) ^ Targets.reciprocal p = (ENNReal.ofReal (h^d)) ^ Targets.reciprocal q := by
    rw [← ENNReal.rpow_add _ _ hw ENNReal.ofReal_ne_top,sub_add_cancel]
  rw [← H]
  ac_rfl

/-- Equality in the original weighted embedding iff exactly one coefficient
is nonzero. Uses the uniform strict gap above, not finite-support reduction. -/
theorem embedding_equality_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p q : ℝ≥0∞) (hp : p ≠ 0) (hpq : p < q) (f : Seq d)
    (hn : f ≠ 0) (hf : SeqMem h p f) :
    (seqNorm h q f = (ENNReal.ofReal (h^d)) ^ (Targets.reciprocal q-Targets.reciprocal p) * seqNorm h p f) ↔
      ∃ (z : ℂ) (m : Lattice d), z ≠ 0 ∧ f = fun n => z * delta h m n := by
  classical
  constructor
  · intro he
    have hw : ENNReal.ofReal (h^d) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hh d)).ne'
    rw [seqNorm_weight h hh q,seqNorm_weight h hh p,← mul_assoc,
      ← ENNReal.rpow_add _ _ hw ENNReal.ofReal_ne_top,sub_add_cancel] at he
    have hpow0 : (ENNReal.ofReal (h^d)) ^ Targets.reciprocal q ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hw) ENNReal.ofReal_ne_top).ne'
    have hpowt : (ENNReal.ofReal (h^d)) ^ Targets.reciprocal q ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (show 0 ≤ Targets.reciprocal q from ENNReal.toReal_nonneg) ENNReal.ofReal_ne_top
    have EQ := (ENNReal.mul_right_inj hpow0 hpowt).mp he
    rw [seqNorm_one_count,seqNorm_one_count] at EQ
    obtain ⟨m,hm⟩ : ∃ m, f m ≠ 0 := by
      by_contra! H
      exact hn (funext fun n => H n)
    have H (n : Lattice d) (hne : n ≠ m) : f n = 0 := by
      by_contra hc
      have Hfin : seqNorm 1 p f < ⊤ := (seqMem_one_of_weight h hh p f hf).2
      rw [seqNorm_one_count] at Hfin
      exact (ne_of_lt (counting_embedding_strict_candidate f p q hp hpq Hfin n m hne hc hm)) EQ
    refine ⟨f m * (h:ℂ)^d,m,mul_ne_zero hm (pow_ne_zero _ (by exact_mod_cast hh.ne')),?_⟩
    funext n
    by_cases hn' : n=m
    · subst n
      simp [delta,pow_ne_zero d (show (h:ℂ)≠0 by exact_mod_cast hh.ne')]
    · simp [delta,hn',H n hn']
  · rintro ⟨z,m,hz,rfl⟩
    exact embedding_delta_equality_candidate h hh p q hp hpq.le z m

theorem embeddingAll_candidate : Targets.Embedding := by
  intro d h p q hd hh hp hpq
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  dsimp only
  rw [← embedding_physical_factor_candidate d h hh p q]
  exact ⟨fun f _ => lattice_embedding_bound h hh p q hp0 hpq f,
    embedding_weight_attained h hh p q hp0 hpq,
    fun f hpq' hn hf => embedding_equality_candidate h hh p q hp0 hpq' f hn hf⟩

example : Targets.Embedding := embeddingAll_candidate
end Hartley
