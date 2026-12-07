import Hartley.PlancherelComplete
import Hartley.FourierInterpolation

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace Hartley

/-- Membership transfer for positive finite lattice weights. We use the
unit-spacing norm to avoid taking negative powers of a possibly zero weight. -/
theorem seqMem_weight_of_unit_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) (f : Seq d) (hf : SeqMem 1 p f) : SeqMem h p f := by
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  change seqNorm h p f < ⊤
  rw [seqNorm_weight h hh p]
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top).lt_top hf.2

theorem seqMem_embedding_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p q : ℝ≥0∞) (hp : p ≠ 0) (hpq : p ≤ q) (f : Seq d)
    (hf : SeqMem h p f) : SeqMem h q f := by
  apply seqMem_weight_of_unit_candidate h hh
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  have H : seqNorm 1 q f ≤ seqNorm 1 p f := by
    rw [seqNorm_one_count, seqNorm_one_count]
    exact counting_embedding f p q hp hpq
  exact H.trans_lt (seqMem_one_of_weight h hh p f hf).2

/-- A finite cut is exactly the corresponding Fourier partial sum. -/
theorem fourier_cut_eq_partial_candidate {d : ℕ} (h : ℝ)
    (s : Finset (Lattice d)) (f : Seq d) : fourier h (cut s f) = fourierPartial h s f := by
  classical
  funext y
  unfold fourier fourierPartial
  congr 1
  rw [tsum_eq_sum (s := s)]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [cut_apply, if_pos hn]
  · intro n hn
    rw [cut_apply, if_neg hn, zero_mul]

/-- Fatou's inequality after extracting an a.e. convergent subsequence.
The v4.24.0 API has these two lemmas, not the newer direct limit-in-measure bound. -/
theorem eLpNorm_bound_in_measure_candidate {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (l : Filter ι) [l.NeBot] [l.IsCountablyGenerated]
    (p C : ℝ≥0∞) (F : ι → X → ℂ) (G : X → ℂ)
    (hF : ∀ i, AEStronglyMeasurable (F i) μ)
    (hb : ∀ i, eLpNorm (F i) p μ ≤ C)
    (ht : TendstoInMeasure μ F l G) : eLpNorm G p μ ≤ C := by
  obtain ⟨ns, _, hns⟩ := ht.exists_seq_tendsto_ae'
  exact (MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (p := p)
    (fun n => hF (ns n)) G hns).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun n => hb (ns n)))

/-- The same L² transform is in L^{p'} for every f in weighted l^p,
including p=1 (where p'=infinity). No pointwise summability for p>1. -/
theorem fourierHY_weighted_candidate {d : ℕ} (hd : 0 < d) (h : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp2 : p ≤ 2) (f : Seq d) (hf : SeqMem h p f) :
    MemLp (hilbertTransform .fourier h hh f) (Targets.conjExp p) (freqMeasure d h) ∧
    freqNorm h (Targets.conjExp p) (hilbertTransform .fourier h hh f) ≤ seqNorm h p f := by
  have hp0 := ne_of_gt (zero_lt_one.trans_le hp)
  have h2 := seqMem_embedding_candidate h hh p 2 hp0 hp2 f hf
  rw [hilbertTransform_of_mem _ _ _ _ h2]
  let G := weightedSynthesis .fourier h hh f h2
  have hG := weightedSynthesis_mem_candidate .fourier h hh f h2
  have hF (s : Finset (Lattice d)) : AEStronglyMeasurable (physicalPartial .fourier h s f) (freqMeasure d h) :=
    (physicalPartial_continuous .fourier h s f).aestronglyMeasurable
  have H := tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) (by norm_num)
    hF hG.1 (weightedSynthesis_partial_limit_candidate .fourier h hh f h2)
  have hb (s : Finset (Lattice d)) : freqNorm h (Targets.conjExp p) (physicalPartial .fourier h s f) ≤ seqNorm h p f := by
    rw [physicalPartial_fourier, ← fourier_cut_eq_partial_candidate]
    exact (fourier_bound_from_C_candidate h hh p hp0 (cut s f)
      (fourierHY_finite_constant_candidate d h p hd hh hp hp2).le).trans
      (cut_norm_le h hh p hp0 s f)
  have B : freqNorm h (Targets.conjExp p) G ≤ seqNorm h p f :=
    eLpNorm_bound_in_measure_candidate (freqMeasure d h) atTop _ _ _ _ hF hb H
  exact ⟨⟨hG.1, B.trans_lt hf.2⟩, B⟩

/-- Equality on arbitrary scalar point masses at h=1, including the zero scalar. -/
theorem fourier_point_equality_unit_candidate {d : ℕ} (p : ℝ≥0∞) (hp : 1 ≤ p)
    (m : Lattice d) (c : ℂ) : freqNorm 1 (Targets.conjExp p) (fourier 1 (Finsupp.single m c)) =
      seqNorm 1 p (Finsupp.single m c) := by
  have hp0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hq0 : Targets.conjExp p ≠ 0 := by
    unfold Targets.conjExp
    exact ENNReal.inv_ne_zero.mpr (ne_of_lt (tsub_le_self.trans_lt ENNReal.one_lt_top))
  have E : (Finsupp.single m c : Seq d) = fun n => c * Finsupp.single m (1:ℂ) n := by
    funext n; by_cases H : n = m <;> simp [H]
  have T : fourier 1 (Finsupp.single m c) = fun y => c * fourier 1 (Finsupp.single m 1) y := by
    funext y
    unfold fourier
    rw [E]
    simp only [Complex.ofReal_one, one_pow, one_mul, mul_assoc, tsum_mul_left]
  rw [T, E, seqNorm_scalar, unit_point_norm p hp0]
  change eLpNorm (fun y => c * fourier 1 (Finsupp.single m 1) y) _ _ = _
  calc
    _ = ‖c‖ₑ * freqNorm 1 (Targets.conjExp p) (fourier 1 (Finsupp.single m 1)) := by
      simpa [freqNorm, Pi.smul_apply, smul_eq_mul] using eLpNorm_const_smul c
        (fourier 1 (Finsupp.single m (1:ℂ))) (Targets.conjExp p) (freqMeasure d 1)
    _ = _ := by rw [fourier_unit_point_freq_candidate m _ hq0]

/-- Physical equality follows by scaling the individual ratio, not just C_p. -/
theorem fourier_point_equality_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (m : Lattice d) (c : ℂ) :
    freqNorm h (Targets.conjExp p) (fourier h (Finsupp.single m c)) = seqNorm h p (Finsupp.single m c) := by
  classical
  by_cases hc : c = 0
  · subst c
    have hz : fourier h (0 : Seq d) = 0 := by
      funext y
      simp [fourier]
    have hf : (Finsupp.single m (0 : ℂ) : Seq d) = 0 := by simp
    rw [hf, hz]
    simp [freqNorm, seqNorm]
  let f : FinSeq d := Finsupp.single m c
  have hf : (f : Seq d) ≠ 0 := by
    intro H; have J := congrFun H m; exact hc (by simpa [f] using J)
  have hp0 := ne_of_gt (zero_lt_one.trans_le hp)
  have h0 := seqNorm_ne_zero_of_ne_zero 1 (by norm_num) p hp0 f hf
  have h0h := seqNorm_ne_zero_of_ne_zero h hh p hp0 f hf
  have ht := (finsupp_seqMem 1 (by norm_num) p hp0 f).2.ne
  have hth := (finsupp_seqMem h hh p hp0 f).2.ne
  have H := transform_ratio_physical_candidate (@fourier d) h hh p hp f (fourier_physical_scale h)
    (fourier_continuous 1 (by norm_num) f (seqMem_one_summable 1 (by norm_num) f
      (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero f)))
  rw [show freqNorm 1 (Targets.conjExp p) (fourier 1 f) = seqNorm 1 p f from
      fourier_point_equality_unit_candidate p hp m c, ENNReal.div_self h0 ht] at H
  calc
    freqNorm h (Targets.conjExp p) (fourier h f) =
      (freqNorm h (Targets.conjExp p) (fourier h f) / seqNorm h p f) * seqNorm h p f :=
        (ENNReal.div_mul_cancel h0h hth).symm
    _ = _ := by rw [H, one_mul]

/-- Entire printed HY proposition, on the same representative as Plancherel.
The p=1 agreement with the original series is supplied by V30. -/
def Targets.FourierHYAll : Prop := ∀ (d : ℕ) (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞),
  0 < d → 1 ≤ p → p ≤ 2 →
  C (@fourier d) h p = 1 ∧
  (∀ f : Seq d, SeqMem h p f → MemLp (hilbertTransform .fourier h hh f) (conjExp p) (freqMeasure d h) ∧
    freqNorm h (conjExp p) (hilbertTransform .fourier h hh f) ≤ seqNorm h p f) ∧
  (∀ (m : Lattice d) (c : ℂ),
    freqNorm h (conjExp p) (hilbertTransform .fourier h hh (Finsupp.single m c)) = seqNorm h p (Finsupp.single m c)) ∧
  (∀ f : Seq d, SeqMem h 1 f → hilbertTransform .fourier h hh f =ᵐ[freqMeasure d h] fourier h f)

theorem FourierHYAll_candidate : Targets.FourierHYAll := by
  intro d h hh p hd hp hp2
  refine ⟨fourierHY_finite_constant_candidate d h p hd hh hp hp2,
    fourierHY_weighted_candidate hd h hh p hp hp2, ?_, ?_⟩
  · intro m c
    let f : FinSeq d := Finsupp.single m c
    have h1 := finsupp_seqMem h hh 1 one_ne_zero f
    have h2 := finsupp_seqMem h hh 2 (by norm_num) f
    rw [hilbertTransform_of_mem _ _ _ _ h2]
    have H := weightedSynthesis_absolute_agreement_candidate .fourier h hh f h1 h2
    rw [physicalSeries_fourier] at H
    change eLpNorm _ _ _ = _
    rw [eLpNorm_congr_ae H]
    exact fourier_point_equality_candidate h hh p hp m c
  · intro f h1
    have h2 := seqMem_embedding_candidate h hh 1 2 one_ne_zero (by norm_num) f h1
    rw [hilbertTransform_of_mem _ _ _ _ h2]
    simpa only [physicalSeries_fourier] using weightedSynthesis_absolute_agreement_candidate .fourier h hh f h1 h2

example : Targets.FourierHYAll := FourierHYAll_candidate
end Hartley
