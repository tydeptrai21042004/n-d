import Hartley.Extensions.SpectralConjugacy
import Hartley.Extensions.SeparableUpper

open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Hartley

/-! V55. Sharp (1,2,2) and (2,1,2) constants through physical localization.
The passage from full-space optimal constants to c00 is the previously
proved signed-series density theorem, not an assumed extremizer. -/

theorem KFull_ge_pair_v55_candidate {d : ℕ} (B : Targets.Product d) (h : ℝ)
    (p q r : ℝ≥0∞) (f g : Seq d) (hf : f ≠ 0) (hg : g ≠ 0)
    (hfm : SeqMem h p f) (hgm : SeqMem h q g) :
    seqNorm h r (B h f g)/(seqNorm h p f*seqNorm h q g) ≤ Targets.KFull B h p q r := by
  unfold Targets.KFull
  exact le_iSup_of_le ⟨f,hf,hfm⟩ (le_iSup_of_le ⟨g,hg,hgm⟩ le_rfl)

theorem operator_bound_from_ratios_v55_candidate {d : ℕ} (h : ℝ)
    (T : PhysicalL2 d h →L[ℂ] PhysicalL2 d h) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (H : ∀ G : PhysicalL2 d h, G ≠ 0 → ENNReal.ofReal ‖T G‖/ENNReal.ofReal ‖G‖ ≤ c) :
    ENNReal.ofReal ‖T‖ ≤ c := by
  rw [← ENNReal.ofReal_toReal hc]
  apply ENNReal.ofReal_le_ofReal
  apply T.opNorm_le_bound ENNReal.toReal_nonneg
  intro G
  by_cases hG : G = 0
  · simp [hG]
  have h := (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hG)))
    ENNReal.ofReal_ne_top).mp (H G hG)
  rw [← ENNReal.ofReal_toReal hc,← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).mp h

/-- Recover a nonzero input sequence for a nonzero physical L² vector. -/
theorem nonzero_hilbert_preimage_v55_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (k : HilbertKernel) (G : PhysicalL2 d h) (hG : G ≠ 0) :
    ∃ f : Seq d, ∃ _hf : SeqMem h 2 f, f ≠ 0 ∧
      hilbertTransform k h hh f = G ∧ seqNorm h 2 f = ENNReal.ofReal ‖G‖ := by
  obtain ⟨f,hf,E⟩ := weightedSynthesis_surjective_candidate k h hh G
  have H := weightedSynthesis_norm_candidate k h hh f hf
  rw [E,freqNorm,← Lp.enorm_def,← ofReal_norm_eq_enorm] at H
  have hfn : f ≠ 0 := by
    intro Z
    rw [Z] at H
    have h0 : ENNReal.ofReal ‖G‖ = 0 := by simpa [seqNorm] using H
    have J := congrArg ENNReal.toReal h0
    rw [ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_zero] at J
    exact hG (norm_eq_zero.mp J)
  exact ⟨f,hf,hfn,by rw [hilbertTransform_of_mem _ _ _ _ hf,E],H.symm⟩

/-- One point mass has unit l1 norm and reaches the upper symbol value
at an interior frequency. All three remaining l2-output constants then
follow by full-space localization followed by finite-support density. -/
theorem sharp_l2_output_v55_candidate {d : ℕ} (hd : 0 < d) (h : ℝ) (hh : 0 < h) :
    Targets.K (@convH d) h 1 2 2 = ENNReal.ofReal (Real.sqrt 2) ∧
    Targets.K (@convH d) h 2 1 2 = ENNReal.ofReal (Real.sqrt 2) ∧
    Targets.K (@convHF d) h 2 1 2 = ENNReal.ofReal (Real.sqrt 2) := by
  let j : Fin d := ⟨0,hd⟩
  let k : FinSeq d := Finsupp.single (basisVec j) 1
  let K : Seq d := k
  have hk : SeqMem 1 1 K := finsupp_seqMem 1 (by norm_num) 1 one_ne_zero k
  have hkn : K ≠ 0 := by
    intro H
    have E := congrFun H (basisVec j)
    simp [K,k] at E
  have hkN : seqNorm 1 1 K = 1 := unit_point_norm 1 one_ne_zero _
  let A := jointHartley 1 K
  have ha : Continuous A := joint_continuous 1 (by norm_num) K hk
  have hb (y : Frequency d) (_ : y ∈ box d 1) : ‖A y‖ ≤ Real.sqrt 2 := by
    change ‖jointHartley 1 k y‖ ≤ _
    rw [show k = Finsupp.single (basisVec j) (1:ℂ) from rfl,joint_unit_transform,Complex.norm_real,Real.norm_eq_abs]
    exact cas_abs_bound _
  let T := physicalMultiplier53 1 A ha.measurable (Real.sqrt 2) (Real.sqrt_nonneg _) hb
  let y₀ : Frequency d := fun _ => Real.pi/4
  have hy : y₀ ∈ box d 1 := openUnitBox_subset d (quarterPoint_open d)
  have hA : ‖A y₀‖ = Real.sqrt 2 := by
    change ‖jointHartley 1 k y₀‖ = _
    rw [show k = Finsupp.single (basisVec j) (1:ℂ) from rfl,joint_unit_transform,basis_phase_candidate]
    simp [y₀,cas_quarter_pi,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hlow : ENNReal.ofReal (Real.sqrt 2) ≤ ENNReal.ofReal ‖T‖ := by
    rw [← hA]
    exact ENNReal.ofReal_le_ofReal (physicalMultiplier53_lower 1 (by norm_num) A ha _ (Real.sqrt_nonneg _) hb y₀ hy)
  have h12 : Targets.YoungAdmissible 1 2 2 := by norm_num [Targets.YoungAdmissible]
  have h21 : Targets.YoungAdmissible 2 1 2 := by
    norm_num [Targets.YoungAdmissible]
    exact add_comm _ _
  have hu12 := (hyConvolution_candidate d 1 1 2 2 hd (by norm_num) h12 (by norm_num) le_rfl le_rfl).2
  have hu21 := hyConvolution_candidate d 1 2 1 2 hd (by norm_num) h21 le_rfl (by norm_num) le_rfl
  have huM : Targets.KFull (@convHF d) 1 2 1 2 ≤ ENNReal.ofReal (Real.sqrt 2) := by
    have H : Targets.KFull (@convHF d) 1 2 1 2 ≤ ENNReal.ofReal (2 ^ (1 - (2:ℝ)⁻¹)) := by
      simpa [Targets.reciprocal] using hu21.1
    rw [show 1 - (2:ℝ)⁻¹ = (2:ℝ)⁻¹ by norm_num] at H
    simpa [Real.sqrt_eq_rpow,one_div] using H
  have hcomm (f : Seq d) (hf : SeqMem 1 2 f) : convH 1 f K = convH 1 K f := by
    rw [joint_transport_full 1 (by norm_num) 2 1 2 h21 f K hf hk,
      joint_transport_full 1 (by norm_num) 1 2 2 h12 K f hk hf]
    unfold convHTransport
    rw [convF_comm_series]
  have hJ (G : PhysicalL2 d 1) (hG : G ≠ 0) :
      ∃ f : Seq d, SeqMem 1 2 f ∧ f ≠ 0 ∧ seqNorm 1 2 f = ENNReal.ofReal ‖G‖ ∧
        seqNorm 1 2 (convH 1 K f) = ENNReal.ofReal ‖T G‖ := by
    obtain ⟨f,hf,hfn,hF,hN⟩ := nonzero_hilbert_preimage_v55_candidate 1 (by norm_num) .joint G hG
    refine ⟨f,hf,hfn,hN,?_⟩
    rw [joint_convolution_L2_norm_v52_candidate 1 (by norm_num) K f hk hf,hF]
    unfold freqNorm
    rw [← eLpNorm_congr_ae (physicalMultiplier53_ae 1 A ha.measurable _ (Real.sqrt_nonneg _) hb G),
      ← Lp.enorm_def,← ofReal_norm_eq_enorm]
  have hMix (G : PhysicalL2 d 1) (hG : G ≠ 0) :
      ∃ f : Seq d, SeqMem 1 2 f ∧ f ≠ 0 ∧ seqNorm 1 2 f = ENNReal.ofReal ‖G‖ ∧
        seqNorm 1 2 (convHF 1 f K) = ENNReal.ofReal ‖T G‖ := by
    obtain ⟨f,hf,hfn,hF,hN⟩ := nonzero_hilbert_preimage_v55_candidate 1 (by norm_num) .fourier G hG
    obtain ⟨hm,E⟩ := mixed_convolution_L2_v52_candidate 1 (by norm_num) f K hf hk
    rw [hF] at E
    refine ⟨f,hf,hfn,hN,?_⟩
    have H : freqNorm 1 2 (hilbertTransform .joint 1 (by norm_num) (convHF 1 f K)) = freqNorm 1 2 (T G) :=
      eLpNorm_congr_ae (E.trans (physicalMultiplier53_ae 1 A ha.measurable _ (Real.sqrt_nonneg _) hb G).symm)
    rw [hilbertTransform_of_mem _ _ _ _ hm,weightedSynthesis_norm_candidate,freqNorm,← Lp.enorm_def,← ofReal_norm_eq_enorm] at H
    exact H
  have l12 : ENNReal.ofReal (Real.sqrt 2) ≤ Targets.KFull (@convH d) 1 1 2 2 := by
    apply hlow.trans
    apply operator_bound_from_ratios_v55_candidate 1 T _ (ne_of_lt (hu12.trans_lt ENNReal.ofReal_lt_top))
    intro G hG
    obtain ⟨f,hf,hfn,hN,hout⟩ := hJ G hG
    have H := KFull_ge_pair_v55_candidate (@convH d) 1 1 2 2 K f hkn hfn hk hf
    simpa [hkN,hN,hout] using H
  have l21 : ENNReal.ofReal (Real.sqrt 2) ≤ Targets.KFull (@convH d) 1 2 1 2 := by
    apply hlow.trans
    apply operator_bound_from_ratios_v55_candidate 1 T _ (ne_of_lt (hu21.2.trans_lt ENNReal.ofReal_lt_top))
    intro G hG
    obtain ⟨f,hf,hfn,hN,hout⟩ := hJ G hG
    have H := KFull_ge_pair_v55_candidate (@convH d) 1 2 1 2 f K hfn hkn hf hk
    rw [hcomm f hf,hout,hN,hkN,mul_one] at H
    exact H
  have lM : ENNReal.ofReal (Real.sqrt 2) ≤ Targets.KFull (@convHF d) 1 2 1 2 := by
    apply hlow.trans
    apply operator_bound_from_ratios_v55_candidate 1 T _ (ne_of_lt (huM.trans_lt ENNReal.ofReal_lt_top))
    intro G hG
    obtain ⟨f,hf,hfn,hN,hout⟩ := hMix G hG
    have H := KFull_ge_pair_v55_candidate (@convHF d) 1 2 1 2 f K hfn hkn hf hk
    rw [hout,hN,hkN,mul_one] at H
    exact H
  have E12 := le_antisymm hu12 l12
  have E21 := le_antisymm hu21.2 l21
  have EM := le_antisymm huM lM
  rw [signed_KFull_eq_K _ hartleyCoeff 1 (by norm_num) 1 2 2 h12 (convH_eq_signed 1)] at E12
  rw [signed_KFull_eq_K _ hartleyCoeff 1 (by norm_num) 2 1 2 h21 (convH_eq_signed 1)] at E21
  rw [signed_KFull_eq_K _ mixedCoeff 1 (by norm_num) 2 1 2 h21 (convHF_eq_signed 1)] at EM
  rw [K_weight_invariant _ h hh 1 2 2 h12 (convH_scale h),
    K_weight_invariant _ h hh 2 1 2 h21 (convH_scale h),
    K_weight_invariant _ h hh 2 1 2 h21 (convHF_scale h)]
  exact ⟨E12,E21,EM⟩

end Hartley
