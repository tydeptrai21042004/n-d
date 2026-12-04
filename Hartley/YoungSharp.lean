import Hartley.YoungAMGM
import Hartley.YoungWitness

open scoped BigOperators ENNReal
open MeasureTheory Filter
namespace Hartley

/-! Direct Young bound on the manuscript's counting spaces. Finite exponents
use the normalized AM–GM argument; the infinite output uses Hölder. -/

/-- Conversion of a finite nonnegative real sum into an extended sum. -/
theorem ofReal_sum_nonnegative {X : Type*} (s : Finset X) (a : X → ℝ)
    (ha : ∀ x, 0 ≤ a x) : ENNReal.ofReal (∑ x ∈ s, a x) = ∑ x ∈ s, ENNReal.ofReal (a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx,
      ENNReal.ofReal_add (ha x) (Finset.sum_nonneg fun y _ => ha y), ih]

/-- The real finite p-moment and actual counting norm agree. -/
theorem seqNorm_finite_real {d : ℕ} (s : Finset (Lattice d)) (f : Seq d)
    (p : ℝ≥0∞) (hp : p ≠ 0) (ht : p ≠ ⊤) (hs : ∀ x ∉ s, f x = 0) :
    seqNorm 1 p f = ENNReal.ofReal ((∑ x ∈ s, ‖f x‖ ^ p.toReal) ^ (1 / p.toReal)) := by
  rw [seqNorm_one_count, count_norm_supported s f p hp ht hs,
    ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
    ofReal_sum_nonnegative s _ (fun x => Real.rpow_nonneg (norm_nonneg _) _)]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg, ofReal_norm_eq_enorm]

/-- The ordinary convolution of finite inputs is supported in the sumset. -/
def youngSumset {d : ℕ} (s t : Finset (Lattice d)) : Finset (Lattice d) :=
  (s ×ˢ t).image (fun xy => xy.1 + xy.2)

theorem convF_support_sumset {d : ℕ} (s t : Finset (Lattice d)) (f g : Seq d)
    (hf : ∀ x ∉ s, f x = 0) (hg : ∀ x ∉ t, g x = 0) (z : Lattice d)
    (hz : z ∉ youngSumset s t) : convF 1 f g z = 0 := by
  classical
  simp only [convF, Complex.ofReal_one, one_pow, one_mul]
  have hterm (x : Lattice d) : f x * g (z-x) = 0 := by
    by_cases hx : x ∈ s
    · have hy : z-x ∉ t := by
        intro hy
        apply hz
        apply Finset.mem_image.mpr
        exact ⟨(x,z-x), Finset.mem_product.mpr ⟨hx,hy⟩, by dsimp; abel⟩
      simp [hg _ hy]
    · simp [hf _ hx]
  simp only [hterm, tsum_zero]

theorem convF_finite_sum {d : ℕ} (s : Finset (Lattice d)) (f g : Seq d)
    (hf : ∀ x ∉ s, f x = 0) (z : Lattice d) :
    convF 1 f g z = ∑ x ∈ s, f x * g (z-x) := by
  simp only [convF, Complex.ofReal_one, one_pow, one_mul]
  apply tsum_eq_sum
  intro x hx
  simp [hf x hx]

/-- A normalized r-moment bound implies an unnormalized r-norm bound. -/
theorem normalized_moment_to_norm {X : Type*} (s : Finset X) (a : X → ℝ)
    (D r : ℝ) (ha : ∀ x, 0 ≤ a x) (hD : 0 < D) (hr : 0 < r)
    (H : ∑ x ∈ s, (a x/D)^r ≤ 1) : (∑ x ∈ s, (a x)^r)^(1/r) ≤ D := by
  simp_rw [Real.div_rpow (ha _) hD.le] at H
  rw [← Finset.sum_div] at H
  have HD : 0 < D^r := Real.rpow_pos_of_pos hD _
  have H' : ∑ x ∈ s, (a x)^r ≤ D^r := by
    have H₀ := (div_le_iff₀ HD).mp H
    simpa using H₀
  calc
    _ ≤ (D^r)^(1/r) := Real.rpow_le_rpow
      (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (ha x) _) H' (by positivity)
    _ = D := by
      rw [← Real.rpow_mul hD.le]
      have E : r*(1/r)=1 := by field_simp [hr.ne']
      rw [E, Real.rpow_one]

/-- Positive real moment of a nonzero finite sequence. -/
theorem finsupp_moment_pos {d : ℕ} (f : FinSeq d) (hf : f ≠ 0) (u : ℝ) :
    0 < ∑ x ∈ f.support, ‖f x‖^u := by
  classical
  have H : ∃ x, f x ≠ 0 := by
    by_contra! hn
    apply hf
    ext x
    simpa using hn x
  obtain ⟨x,hx⟩ := H
  have hx' := Finsupp.mem_support_iff.mpr hx
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) u).trans_le
    (Finset.single_le_sum (fun y _ => Real.rpow_nonneg (norm_nonneg _) u) hx')

/-- If the output exponent is finite, both input exponents are finite,
and their real values satisfy the hypotheses of the direct AM–GM proof. -/
theorem young_finite_exponents (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r)
    (hrt : r ≠ ⊤) : p ≠ ⊤ ∧ q ≠ ⊤ ∧ 0 < p.toReal ∧ 0 < q.toReal ∧
    0 < r.toReal ∧ p.toReal ≤ r.toReal ∧ q.toReal ≤ r.toReal ∧
    1/p.toReal + 1/q.toReal = 1 + 1/r.toReal := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.1)
  have hq0 : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.2.1)
  have hr0 : r ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.2.2.1)
  have hr := ENNReal.toReal_pos hr0 hrt
  have H := young_reciprocal_relation p q r ha
  unfold Targets.reciprocal at H
  simp only [ENNReal.toReal_inv] at H
  have Hp : (p⁻¹).toReal ≤ 1 := by
    have E : p⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr ha.1
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top E
  have Hq : (q⁻¹).toReal ≤ 1 := by
    have E : q⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr ha.2.1
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top E
  simp only [ENNReal.toReal_inv] at Hp Hq
  have hr' : 0 < r.toReal⁻¹ := inv_pos.mpr hr
  have hpt : p ≠ ⊤ := by
    intro E
    rw [E, ENNReal.toReal_top, inv_zero] at H
    linarith
  have hqt : q ≠ ⊤ := by
    intro E
    rw [E, ENNReal.toReal_top, inv_zero] at H
    linarith
  have hp := ENNReal.toReal_pos hp0 hpt
  have hq := ENNReal.toReal_pos hq0 hqt
  have hpr : p.toReal ≤ r.toReal := by
    by_contra! E
    have H' := one_div_lt_one_div_of_lt hr E
    simp only [one_div] at H'
    linarith
  have hqr : q.toReal ≤ r.toReal := by
    by_contra! E
    have H' := one_div_lt_one_div_of_lt hr E
    simp only [one_div] at H'
    linarith
  exact ⟨hpt,hqt,hp,hq,hr,hpr,hqr,by simpa [one_div] using H⟩

/-- The finite-exponent upper bound for the actual Fourier convolution norm. -/
theorem finite_fourier_young {d : ℕ} (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r)
    (hrt : r ≠ ⊤) (f g : FinSeq d) (hf : f ≠ 0) (hg : g ≠ 0) :
    seqNorm 1 r (convF 1 f g) ≤ seqNorm 1 p f * seqNorm 1 q g := by
  classical
  obtain ⟨hpt,hqt,hp,hq,hr,hpr,hqr,he⟩ := young_finite_exponents p q r ha hrt
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.1)
  have hq0 : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.2.1)
  have hr0 : r ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.2.2.1)
  let s := f.support
  let v := g.support
  let t := youngSumset s v
  have fs : ∀ x ∉ s, f x = 0 := fun x hx => Finsupp.notMem_support_iff.mp hx
  have gs : ∀ x ∉ v, g x = 0 := fun x hx => Finsupp.notMem_support_iff.mp hx
  let M : ℝ := ∑ x ∈ s, ‖f x‖^p.toReal
  let N : ℝ := ∑ x ∈ v, ‖g x‖^q.toReal
  let D := M^(1/p.toReal)*N^(1/q.toReal)
  have hM : 0 < M := finsupp_moment_pos f hf _
  have hN : 0 < N := finsupp_moment_pos g hg _
  have hD : 0 < D := mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hN _)
  have H := finite_complex_young_normalized s v t f g p.toReal q.toReal r.toReal
    hp hq hr hpr hqr he gs hM hN
  have H' : ∑ z ∈ t, (‖convF 1 f g z‖/D)^r.toReal ≤ 1 := by
    simpa only [convF_finite_sum s f g fs, D, M, N] using H
  have Hnorm := normalized_moment_to_norm t (fun z => ‖convF 1 f g z‖) D r.toReal
    (fun _ => norm_nonneg _) hD hr H'
  rw [seqNorm_finite_real t _ r hr0 hrt (fun z hz => convF_support_sumset s v f g fs gs z hz),
    seqNorm_finite_real s f p hp0 hpt fs, seqNorm_finite_real v g q hq0 hqt gs,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _)]
  exact ENNReal.ofReal_le_ofReal Hnorm

/-- The endpoint r=∞ uses actual extended Hölder conjugates, including
p=1,q=∞ and p=∞,q=1. -/
theorem fourier_young_top {d : ℕ} (p q : ℝ≥0∞)
    (ha : Targets.YoungAdmissible p q ⊤) (f g : Seq d)
    (hf : SeqMem 1 p f) (hg : SeqMem 1 q g) :
    seqNorm 1 ⊤ (convF 1 f g) ≤ seqNorm 1 p f * seqNorm 1 q g := by
  have hq0 : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.2.1)
  letI : ENNReal.HolderConjugate p q := ⟨by simpa using ha.2.2.2⟩
  rw [seqNorm_one_count, count_norm_top, seqNorm_one_count, seqNorm_one_count]
  apply iSup_le
  intro z
  let e : Lattice d ≃ Lattice d := preimageEquiv (0 : Fin 4) z
  let u : Seq d := fun x => f x * g (e x)
  have H : eLpNorm u 1 Measure.count ≤ eLpNorm f p Measure.count * eLpNorm g q Measure.count := by
    have H₀ := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := (1 : ℝ≥0∞))
      (count_aeStronglyMeasurable (fun x => g (e x))) (count_aeStronglyMeasurable f)
    simpa only [u, Pi.smul_apply, smul_eq_mul, count_norm_equiv g e q hq0] using H₀
  have hs : Summable (fun x => ‖u x‖) := by
    simpa [u,e,preimageEquiv] using young_absolute_equiv 1 (by norm_num) p q ⊤ ha f g hf hg e
  have hsum : ‖∑' x, u x‖ ≤ ∑' x, ‖u x‖ := norm_tsum_le_tsum_norm hs
  have H₁ : ‖∑' x, u x‖ₑ ≤ eLpNorm u 1 Measure.count := by
    rw [count_norm_formula u 1 (by norm_num) (by simp) (count_aeStronglyMeasurable u)]
    simp only [ENNReal.toReal_one, one_div_one, ENNReal.rpow_one]
    rw [← ofReal_norm_eq_enorm]
    exact (ENNReal.ofReal_le_ofReal hsum).trans_eq (by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs]
      simp only [ofReal_norm_eq_enorm])
  have E : convF 1 f g z = ∑' x, u x := by
    simp [convF, u, e, preimageEquiv, hartleyPreimage]
  rw [E]
  exact H₁.trans H

/-- Sharp finite and full Fourier Young constants for all admissible exponents. -/
theorem K_F_eq_one {d : ℕ} (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞)
    (ha : Targets.YoungAdmissible p q r) : Targets.K (@convF d) h p q r = 1 := by
  apply le_antisymm _ (K_F_lower_one h hh p q r ha)
  rw [K_weight_invariant (@convF d) h hh p q r ha (convF_scale h)]
  unfold Targets.K
  apply iSup_le; intro f
  apply iSup_le; intro g
  have hp : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.1)
  have hq : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.2.1)
  have hf : (f.val : Seq d) ≠ 0 := by
    intro H; apply f.property; ext x; exact congrFun H x
  have hg : (g.val : Seq d) ≠ 0 := by
    intro H; apply g.property; ext x; exact congrFun H x
  have hfm := finsupp_seqMem 1 (by norm_num) p hp f.val
  have hgm := finsupp_seqMem 1 (by norm_num) q hq g.val
  have h0 := mul_ne_zero (seqNorm_ne_zero_of_ne_zero 1 (by norm_num) p hp _ hf)
    (seqNorm_ne_zero_of_ne_zero 1 (by norm_num) q hq _ hg)
  have ht := (ENNReal.mul_lt_top hfm.2 hgm.2).ne
  apply (ENNReal.div_le_iff h0 ht).2
  rw [one_mul]
  by_cases hrt : r = ⊤
  · subst r
    exact fourier_young_top p q ha f.val g.val hfm hgm
  · exact finite_fourier_young p q r ha hrt f.val g.val f.property g.property

theorem KFull_F_eq_one {d : ℕ} (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞)
    (ha : Targets.YoungAdmissible p q r) : Targets.KFull (@convF d) h p q r = 1 := by
  rw [signed_KFull_eq_K _ fourierCoeff h hh p q r ha (convF_eq_signed h)]
  exact K_F_eq_one h hh p q r ha

theorem fourier_young_bound {d : ℕ} (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞)
    (ha : Targets.YoungAdmissible p q r) (f g : Seq d) (hf : SeqMem h p f) (hg : SeqMem h q g) :
    seqNorm h r (convF h f g) ≤ seqNorm h p f * seqNorm h q g := by
  have H := signed_full_bound (@convF d) fourierCoeff h hh p q r ha (convF_eq_signed h) f g hf hg
  rw [K_F_eq_one h hh p q r ha, one_mul] at H
  exact H

/-- Full candidate for Targets.FourierYoung; Fourier factorization is a separate target. -/
theorem fourierYoung_candidate : Targets.FourierYoung := by
  intro d h p q r hd hh ha
  refine ⟨K_F_eq_one h hh p q r ha, KFull_F_eq_one h hh p q r ha, ?_⟩
  intro f g hf hg
  have H := fourier_young_bound h hh p q r ha f g hf hg
  refine ⟨fun n => young_absolute_fourier h hh p q r ha f g hf hg n, ?_, H⟩
  exact ⟨(measurable_of_countable (convF h f g)).aestronglyMeasurable,
    H.trans_lt (ENNReal.mul_lt_top hf.2 hg.2)⟩

end Hartley
