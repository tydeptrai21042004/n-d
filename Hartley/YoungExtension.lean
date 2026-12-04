import Hartley.YoungConvergence

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
namespace Hartley

/-- Restriction to finite input supports, with zero extension. -/
noncomputable def cut {d : ℕ} (s : Finset (Lattice d)) (f : Seq d) : FinSeq d :=
  (⟨s, fun x => if x ∈ s then f x else 0, by intro x hx; simp [hx]⟩ : SupportedInput (Lattice d)).toFinsupp

theorem cut_apply {d : ℕ} (s : Finset (Lattice d)) (f : Seq d) (x : Lattice d) :
    cut s f x = if x ∈ s then f x else 0 := supported_toFinsupp_apply _ _

/-- Monotonicity in the pointwise extended norm, valid even at infinity. -/
theorem count_norm_pointwise_le {d : ℕ} (p : ℝ≥0∞) (hp : p ≠ 0) (f g : Seq d)
    (H : ∀ x, ‖f x‖ₑ ≤ ‖g x‖ₑ) : seqNorm 1 p f ≤ seqNorm 1 p g := by
  rw [seqNorm_one_count, seqNorm_one_count]
  by_cases ht : p = ⊤
  · subst p
    rw [count_norm_top, count_norm_top]
    exact iSup_mono H
  · rw [count_norm_formula _ p hp ht (count_aeStronglyMeasurable _),
      count_norm_formula _ p hp ht (count_aeStronglyMeasurable _)]
    exact ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun x =>
      ENNReal.rpow_le_rpow (H x) ENNReal.toReal_nonneg) (by positivity)

theorem cut_norm_le {d : ℕ} (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞) (hp : p ≠ 0)
    (s : Finset (Lattice d)) (f : Seq d) : seqNorm h p (cut s f) ≤ seqNorm h p f := by
  rw [seqNorm_weight h hh p, seqNorm_weight h hh p]
  apply mul_le_mul_left'
  apply count_norm_pointwise_le p hp
  intro x
  by_cases hx : x ∈ s <;> simp [cut_apply,hx]

/-- Nonzero functions have positive norm for positive lattice weight. -/
theorem seqNorm_ne_zero_of_ne_zero {d : ℕ} (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞) (hp : p ≠ 0)
    (f : Seq d) (hf : f ≠ 0) : seqNorm h p f ≠ 0 := by
  have hc : seqNorm 1 p f ≠ 0 := by
    intro H
    apply hf
    funext x
    have E := counting_coordinate_le f p hp x
    rw [← seqNorm_one_count, H] at E
    simpa using E
  rw [seqNorm_weight h hh p]
  exact mul_ne_zero (ne_of_gt (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (pow_pos hh d))
    ENNReal.ofReal_ne_top)) hc

/-- Every finite-support input belongs to every positive-exponent space. -/
theorem finsupp_seqMem {d : ℕ} (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞) (hp : p ≠ 0)
    (f : FinSeq d) : SeqMem h p f := by
  refine ⟨(measurable_of_countable (fun x => f x)).aestronglyMeasurable, ?_⟩
  have H : seqNorm 1 p f < ⊤ := by
    rw [seqNorm_one_count]
    by_cases ht : p = ⊤
    · subst p
      rw [count_norm_top]
      have hb : (⨆ x, ‖f x‖ₑ) ≤ ∑ x ∈ f.support, ‖f x‖ₑ := by
        apply iSup_le
        intro x
        by_cases hx : x ∈ f.support
        · exact Finset.single_le_sum (f := fun y : Lattice d => (‖f y‖ₑ : ℝ≥0∞))
            (fun _ _ => zero_le _) hx
        · simp [show f x = 0 by simpa [Finsupp.mem_support_iff] using hx]
      exact hb.trans_lt (ENNReal.sum_lt_top.2 (fun _ _ => enorm_lt_top))
    · rw [count_norm_supported f.support f p hp ht (supportedOfFinsupp f).vanishes]
      have hs : (∑ x ∈ f.support, (‖f x‖ₑ : ℝ≥0∞) ^ p.toReal) ≠ ⊤ :=
        ENNReal.sum_ne_top.2 (fun _ _ =>
          ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg enorm_ne_top)
      exact (ENNReal.rpow_ne_top_of_nonneg
        (div_nonneg zero_le_one ENNReal.toReal_nonneg) hs).lt_top
  change seqNorm h p (f : Seq d) < ⊤
  rw [seqNorm_weight h hh p]
  exact ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top).lt_top H

/-- A bound on every finite output moment controls the entire counting norm.
The infinity case uses a single output coordinate instead of density. -/
theorem count_norm_limit_bound {d : ℕ} (r : ℝ≥0∞) (hr : r ≠ 0) (u : Seq d) (C : ℝ≥0∞)
    (H : ∀ t : Finset (Lattice d), ∃ v : Finset (Lattice d) → Seq d,
      (∀ x ∈ t, Tendsto (fun s => v s x) atTop (𝓝 (u x))) ∧
      (∀ s, seqNorm 1 r (v s) ≤ C)) : seqNorm 1 r u ≤ C := by
  rw [seqNorm_one_count]
  by_cases ht : r = ⊤
  · subst r
    rw [count_norm_top]
    apply iSup_le
    intro x
    obtain ⟨v,hv,hb⟩ := H {x}
    have hc : Tendsto (fun s => ‖v s x‖ₑ) atTop (𝓝 ‖u x‖ₑ) :=
      (continuous_enorm.tendsto (u x)).comp (hv x (Finset.mem_singleton_self x))
    apply le_of_tendsto hc
    exact Eventually.of_forall fun s => (counting_coordinate_le (v s) ⊤ (by simp) x).trans
      (by simpa only [seqNorm_one_count] using hb s)
  · have hrR := ENNReal.toReal_pos hr ht
    rw [count_norm_formula u r hr ht (count_aeStronglyMeasurable u), one_div]
    apply (ENNReal.rpow_inv_le_iff hrR).2
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro t
    obtain ⟨v,hv,hb⟩ := H t
    have hlim : Tendsto (fun s => ∑ x ∈ t, ‖v s x‖ₑ ^ r.toReal) atTop
        (𝓝 (∑ x ∈ t, ‖u x‖ₑ ^ r.toReal)) := by
      apply tendsto_finset_sum
      intro x hx
      exact ((continuous_enorm.tendsto (u x)).comp (hv x hx)).ennrpow_const _
    apply le_of_tendsto hlim
    exact Eventually.of_forall fun s => by
      have B := hb s
      rw [seqNorm_one_count, count_norm_formula _ r hr ht (count_aeStronglyMeasurable _), one_div] at B
      exact (ENNReal.sum_le_tsum t).trans ((ENNReal.rpow_inv_le_iff hrR).1 B)

/-- All second-input preimages needed for finitely many output points. -/
def needed {d : ℕ} (s t : Finset (Lattice d)) : Finset (Lattice d) :=
  (s ×ˢ t).biUnion fun xz => Finset.univ.image (fun j : Fin 4 => hartleyPreimage j xz.1 xz.2)

theorem mem_needed {d : ℕ} (s t : Finset (Lattice d)) (x z : Lattice d)
    (hx : x ∈ s) (hz : z ∈ t) (j : Fin 4) : hartleyPreimage j x z ∈ needed s t := by
  classical
  apply Finset.mem_biUnion.mpr
  exact ⟨(x,z), Finset.mem_product.mpr ⟨hx,hz⟩, Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩

/-- The cutoff convolution equals the desired partial sum simultaneously at
all points in a chosen output set. This avoids L∞ norm-density altogether. -/
theorem signed_cut_eq_partial {d : ℕ} (c : Fin 4 → ℂ) (f g : Seq d)
    (s t : Finset (Lattice d)) (z : Lattice d) (hz : z ∈ t) :
    signedSeries c (cut s f) (cut (needed s t) g) z =
      ∑ x ∈ s, f x * ∑ j : Fin 4, g (hartleyPreimage j x z) * c j := by
  unfold signedSeries
  rw [tsum_eq_sum (s := s)]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [cut_apply,if_pos hx]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [cut_apply,if_pos (mem_needed s t x z hx hz j)]
  · intro x hx
    simp [cut_apply,hx]

theorem signed_cut_tendsto {d : ℕ} (c : Fin 4 → ℂ) (f g : Seq d)
    (t : Finset (Lattice d)) (z : Lattice d) (hz : z ∈ t)
    (hs : Summable (fun x => f x * ∑ j : Fin 4, g (hartleyPreimage j x z) * c j)) :
    Tendsto (fun s : Finset (Lattice d) => signedSeries c (cut s f) (cut (needed s t) g) z)
      atTop (𝓝 (signedSeries c f g z)) := by
  have E : (fun s : Finset (Lattice d) => signedSeries c (cut s f) (cut (needed s t) g) z) =
      (fun s : Finset (Lattice d) => ∑ x ∈ s, f x * ∑ j : Fin 4, g (hartleyPreimage j x z) * c j) :=
    funext fun s => signed_cut_eq_partial c f g s t z hz
  rw [E]
  exact hs.hasSum


/-- Weighted version of the finite-output limit principle. -/
theorem lattice_norm_limit_bound {d : ℕ} (h : ℝ) (hh : 0 < h) (r : ℝ≥0∞)
    (hr : r ≠ 0) (u : Seq d) (C : ℝ≥0∞)
    (H : ∀ t : Finset (Lattice d), ∃ v : Finset (Lattice d) → Seq d,
      (∀ x ∈ t, Tendsto (fun s => v s x) atTop (𝓝 (u x))) ∧
      (∀ s, seqNorm h r (v s) ≤ C)) : seqNorm h r u ≤ C := by
  let w := (ENNReal.ofReal (h^d)) ^ Targets.reciprocal r
  have hw0 : w ≠ 0 := ne_of_gt (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (pow_pos hh d)) ENNReal.ofReal_ne_top)
  have hwt : w ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  rw [seqNorm_weight h hh r]
  change w * seqNorm 1 r u ≤ C
  rw [mul_comm]
  apply (ENNReal.le_div_iff_mul_le (Or.inl hw0) (Or.inl hwt)).1
  apply count_norm_limit_bound r hr u (C / w)
  intro t
  obtain ⟨v,hv,hb⟩ := H t
  refine ⟨v,hv,fun s => ?_⟩
  apply (ENNReal.le_div_iff_mul_le (Or.inl hw0) (Or.inl hwt)).2
  rw [mul_comm, ← seqNorm_weight h hh r]
  exact hb s

/-- Direct-series identities on all functions. These follow from linearity
of scalar multiplication of a totalized sum, not from Young's inequality. -/
theorem convH_eq_signed {d : ℕ} (h : ℝ) (f g : Seq d) (z : Lattice d) :
    convH h f g z = (h : ℂ)^d * signedSeries hartleyCoeff f g z := by
  unfold convH signedSeries
  simp_rw [hartley_preimage_sum, div_eq_mul_inv, ← mul_assoc]
  rw [tsum_mul_right]
  ring

theorem convHF_eq_signed {d : ℕ} (h : ℝ) (f g : Seq d) (z : Lattice d) :
    convHF h f g z = (h : ℂ)^d * signedSeries mixedCoeff f g z := by
  unfold convHF signedSeries
  simp_rw [mixed_preimage_sum, div_eq_mul_inv, ← mul_assoc]
  rw [tsum_mul_right]
  ring

noncomputable def fourierCoeff (j : Fin 4) : ℂ := if j = 0 then 1 else 0

theorem convF_eq_signed {d : ℕ} (h : ℝ) (f g : Seq d) (z : Lattice d) :
    convF h f g z = (h : ℂ)^d * signedSeries fourierCoeff f g z := by
  unfold convF signedSeries
  simp [fourierCoeff, hartleyPreimage]

/-- Any bound on all finite-support ratios implies the full pointwise
convolution norm bound. The only analytic hypothesis is admissibility,
used to prove summability through Hölder in YoungConvergence. -/
theorem signed_full_bound {d : ℕ} (B : Targets.Product d) (c : Fin 4 → ℂ)
    (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r)
    (hB : ∀ f g z, B h f g z = (h : ℂ)^d * signedSeries c f g z)
    (f g : Seq d) (hf : SeqMem h p f) (hg : SeqMem h q g) :
    seqNorm h r (B h f g) ≤ Targets.K B h p q r * (seqNorm h p f * seqNorm h q g) := by
  have hp : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.1)
  have hq : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.2.1)
  have hr : r ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.2.2.1)
  apply lattice_norm_limit_bound h hh r hr
  intro t
  let v (s : Finset (Lattice d)) := B h (cut s f) (cut (needed s t) g)
  refine ⟨v,?_,?_⟩
  · intro z hz
    have H := signed_cut_tendsto c f g t z hz (signed_summand_summable h hh p q r ha f g hf hg c z)
    simpa only [v,hB] using (tendsto_const_nhds.mul H :
      Tendsto (fun s => (h : ℂ)^d * signedSeries c (cut s f) (cut (needed s t) g) z)
        atTop (𝓝 ((h : ℂ)^d * signedSeries c f g z)))
  · intro s
    let F := cut s f
    let G := cut (needed s t) g
    change seqNorm h r (B h F G) ≤ _
    by_cases hF : F = 0
    · have H : B h F G = 0 := by funext z; simp [hB,hF,signedSeries]
      simp [H,seqNorm]
    by_cases hG : G = 0
    · have H : B h F G = 0 := by funext z; simp [hB,hG,signedSeries]
      simp [H,seqNorm]
    have hF' : (F : Seq d) ≠ 0 := by
      intro H; apply hF; ext x; exact congrFun H x
    have hG' : (G : Seq d) ≠ 0 := by
      intro H; apply hG; ext x; exact congrFun H x
    have hden0 := mul_ne_zero (seqNorm_ne_zero_of_ne_zero h hh p hp F hF')
      (seqNorm_ne_zero_of_ne_zero h hh q hq G hG')
    have hdenT := (ENNReal.mul_lt_top (finsupp_seqMem h hh p hp F).2 (finsupp_seqMem h hh q hq G).2).ne
    have H : seqNorm h r (B h F G) / (seqNorm h p F * seqNorm h q G) ≤ Targets.K B h p q r := by
      unfold Targets.K
      exact le_trans (le_iSup (fun g : {g : FinSeq d // g ≠ 0} =>
        seqNorm h r (B h F g.val) / (seqNorm h p F * seqNorm h q g.val)) ⟨G,hG⟩)
        (le_iSup (fun f : {f : FinSeq d // f ≠ 0} => ⨆ g : {g : FinSeq d // g ≠ 0},
          seqNorm h r (B h f.val g.val) / (seqNorm h p f.val * seqNorm h q g.val)) ⟨F,hF⟩)
    exact ((ENNReal.div_le_iff hden0 hdenT).1 H).trans
      (mul_le_mul_left' (mul_le_mul' (cut_norm_le h hh p hp s f)
        (cut_norm_le h hh q hq (needed s t) g)) _)

/-- Finite support suffices for the optimal constant, including when one
input or the output exponent equals infinity. -/
theorem signed_KFull_eq_K {d : ℕ} (B : Targets.Product d) (c : Fin 4 → ℂ)
    (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r)
    (hB : ∀ f g z, B h f g z = (h : ℂ)^d * signedSeries c f g z) :
    Targets.KFull B h p q r = Targets.K B h p q r := by
  have hp : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.1)
  have hq : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.2.1)
  apply le_antisymm
  · unfold Targets.KFull
    apply iSup_le; intro f
    apply iSup_le; intro g
    have h0 := mul_ne_zero (seqNorm_ne_zero_of_ne_zero h hh p hp f.val f.property.1)
      (seqNorm_ne_zero_of_ne_zero h hh q hq g.val g.property.1)
    have ht := (ENNReal.mul_lt_top f.property.2.2 g.property.2.2).ne
    exact (ENNReal.div_le_iff h0 ht).2
      (signed_full_bound B c h hh p q r ha hB f.val g.val f.property.2 g.property.2)
  · unfold Targets.K
    apply iSup_le; intro f
    apply iSup_le; intro g
    have hf : (f.val : Seq d) ≠ 0 := by
      intro H; apply f.property; ext x; exact congrFun H x
    have hg : (g.val : Seq d) ≠ 0 := by
      intro H; apply g.property; ext x; exact congrFun H x
    let F : {f : Seq d // f ≠ 0 ∧ SeqMem h p f} := ⟨f.val,hf,finsupp_seqMem h hh p hp f.val⟩
    let G : {g : Seq d // g ≠ 0 ∧ SeqMem h q g} := ⟨g.val,hg,finsupp_seqMem h hh q hq g.val⟩
    unfold Targets.KFull
    exact le_trans (le_iSup (fun g : {g : Seq d // g ≠ 0 ∧ SeqMem h q g} =>
      seqNorm h r (B h F.val g.val) / (seqNorm h p F.val * seqNorm h q g.val)) G)
      (le_iSup (fun f : {f : Seq d // f ≠ 0 ∧ SeqMem h p f} =>
        ⨆ g : {g : Seq d // g ≠ 0 ∧ SeqMem h q g}, seqNorm h r (B h f.val g.val) /
        (seqNorm h p f.val * seqNorm h q g.val)) F)

/-- Full manuscript statement of the dimension-independent Young constants.
All proof dependencies are concrete definitions and theorem candidates. -/
theorem dimensionFreeYoung_candidate : Targets.DimensionFreeYoung := by
  intro d h p q r hd hh ha
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hd)
  have H := K_H_dimension_weighted k h hh p q r ha
  have HF := K_HF_dimension_weighted k h hh p q r ha
  exact ⟨H,HF,
    (signed_KFull_eq_K _ hartleyCoeff h hh p q r ha (convH_eq_signed h)).trans H,
    (signed_KFull_eq_K _ mixedCoeff h hh p q r ha (convHF_eq_signed h)).trans HF⟩

end Hartley
