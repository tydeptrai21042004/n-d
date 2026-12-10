import Hartley.Extensions.SpectralLocalization

open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology InnerProductSpace
namespace Hartley

/-! V54. Exact multiplier spectrum, adjoint, and resolvent, transported by
 the actual weighted Hilbert unitary. All declarations are source candidates. -/

noncomputable def hilbertTransport54 {d : ℕ} (h : ℝ) (hh : 0 < h)
    (B : PhysicalL2 d h →L[ℂ] PhysicalL2 d h) : CoefficientL2 d →L[ℂ] CoefficientL2 d :=
  let U := completePhysicalUnitary (d:=d) .joint h hh
  (U.symm : PhysicalL2 d h →L[ℂ] CoefficientL2 d).comp
    (B.comp (U : CoefficientL2 d →L[ℂ] PhysicalL2 d h))

theorem hilbertTransport54_apply {d : ℕ} (h : ℝ) (hh : 0 < h)
    (B : PhysicalL2 d h →L[ℂ] PhysicalL2 d h) (x : CoefficientL2 d) :
    completePhysicalUnitary .joint h hh (hilbertTransport54 h hh B x) =
      B (completePhysicalUnitary .joint h hh x) := by
  simp [hilbertTransport54]

theorem hilbertTransport54_norm {d : ℕ} (h : ℝ) (hh : 0 < h)
    (B : PhysicalL2 d h →L[ℂ] PhysicalL2 d h) : ‖hilbertTransport54 h hh B‖ = ‖B‖ := by
  let U := completePhysicalUnitary (d:=d) .joint h hh
  let T := hilbertTransport54 h hh B
  apply le_antisymm
  · apply T.opNorm_le_bound (norm_nonneg _)
    intro x
    have E := congrArg norm (hilbertTransport54_apply h hh B x)
    change ‖U (T x)‖ = ‖B (U x)‖ at E
    rw [U.norm_map] at E
    calc
      ‖T x‖ = ‖B (U x)‖ := E
      _ ≤ ‖B‖ * ‖U x‖ := B.le_opNorm (U x)
      _ = ‖B‖ * ‖x‖ := by rw [U.norm_map]
  · apply B.opNorm_le_bound (norm_nonneg _)
    intro G
    have E := congrArg norm (hilbertTransport54_apply h hh B (U.symm G))
    change ‖U (T (U.symm G))‖ = ‖B (U (U.symm G))‖ at E
    rw [U.norm_map,U.apply_symm_apply] at E
    rw [← E,← U.symm.norm_map G]
    exact T.le_opNorm (U.symm G)

/-- Adjoint of a multiplier is multiplication by the conjugate symbol. -/
theorem physicalMultiplier54_adjoint {d : ℕ} (h : ℝ) (A : Frequency d → ℂ)
    (ha : Measurable A) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ y ∈ box d h, ‖A y‖ ≤ M)
    (hc : Measurable (fun y => (starRingEnd ℂ) (A y)))
    (hbc : ∀ y ∈ box d h, ‖(starRingEnd ℂ) (A y)‖ ≤ M) :
    ContinuousLinearMap.adjoint (physicalMultiplier53 h A ha M hM hb) =
      physicalMultiplier53 h (fun y => (starRingEnd ℂ) (A y)) hc M hM hbc := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro G J
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [physicalMultiplier53_ae h A ha M hM hb J,
    physicalMultiplier53_ae h (fun y => (starRingEnd ℂ) (A y)) hc M hM hbc G] with y h1 h2
  rw [h1,h2]
  simp [RCLike.inner_apply,map_mul,mul_assoc,mul_comm,mul_left_comm]

/-- Normality is proved via the actual adjoint and commutation of the two
 pointwise multiplication operators, not assumed as a spectral premise. -/
theorem physicalMultiplier54_normal {d : ℕ} (h : ℝ) (A : Frequency d → ℂ)
    (ha : Continuous A) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ y ∈ box d h, ‖A y‖ ≤ M) :
    let T := physicalMultiplier53 h A ha.measurable M hM hb
    ContinuousLinearMap.adjoint T * T = T * ContinuousLinearMap.adjoint T := by
  let hc : Continuous (fun y => (starRingEnd ℂ) (A y)) := Complex.continuous_conj.comp ha
  have hbc (y : Frequency d) (hy : y ∈ box d h) : ‖(starRingEnd ℂ) (A y)‖ ≤ M := by
    simpa using hb y hy
  dsimp only
  rw [physicalMultiplier54_adjoint h A ha.measurable M hM hb hc.measurable hbc]
  let T := physicalMultiplier53 h A ha.measurable M hM hb
  let S := physicalMultiplier53 h (fun y => (starRingEnd ℂ) (A y)) hc.measurable M hM hbc
  change S*T = T*S
  apply ContinuousLinearMap.ext
  intro G
  change S (T G) = T (S G)
  apply Lp.ext
  filter_upwards [physicalMultiplier53_ae h A ha.measurable M hM hb G,
    physicalMultiplier53_ae h A ha.measurable M hM hb (S G),
    physicalMultiplier53_ae h (fun y => (starRingEnd ℂ) (A y)) hc.measurable M hM hbc G,
    physicalMultiplier53_ae h (fun y => (starRingEnd ℂ) (A y)) hc.measurable M hM hbc (T G)] with y h1 h2 h3 h4
  change (T G) y = _ at h1
  change (T (S G)) y = _ at h2
  change (S G) y = _ at h3
  change (S (T G)) y = _ at h4
  rw [h2,h4,h1,h3]
  ring

theorem hilbertTransport54_adjoint {d : ℕ} (h : ℝ) (hh : 0 < h)
    (B : PhysicalL2 d h →L[ℂ] PhysicalL2 d h) :
    ContinuousLinearMap.adjoint (hilbertTransport54 h hh B) =
      hilbertTransport54 h hh (ContinuousLinearMap.adjoint B) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro x y
  let U := completePhysicalUnitary (d:=d) .joint h hh
  calc
    _ = inner ℂ (U (hilbertTransport54 h hh (ContinuousLinearMap.adjoint B) x)) (U y) :=
      (U.inner_map_map _ _).symm
    _ = inner ℂ (ContinuousLinearMap.adjoint B (U x)) (U y) := by
      rw [hilbertTransport54_apply]
    _ = inner ℂ (U x) (B (U y)) := B.adjoint_inner_left _ _
    _ = inner ℂ (U x) (U (hilbertTransport54 h hh B y)) := by
      rw [hilbertTransport54_apply]
    _ = _ := U.inner_map_map _ _

theorem hilbertTransport54_mul {d : ℕ} (h : ℝ) (hh : 0 < h)
    (A B : PhysicalL2 d h →L[ℂ] PhysicalL2 d h) :
    hilbertTransport54 h hh (A*B) = hilbertTransport54 h hh A * hilbertTransport54 h hh B := by
  apply ContinuousLinearMap.ext
  intro x
  apply (completePhysicalUnitary .joint h hh).injective
  change completePhysicalUnitary .joint h hh (hilbertTransport54 h hh (A*B) x) =
    completePhysicalUnitary .joint h hh (hilbertTransport54 h hh A (hilbertTransport54 h hh B x))
  rw [hilbertTransport54_apply,hilbertTransport54_apply,hilbertTransport54_apply]
  rfl

/-- Positive distance from a continuous symbol range gives a bounded
 reciprocal multiplier. Both inverse identities hold on the complete space. -/
theorem physical_resolvent_v54_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (K : Seq d) (hK : SeqMem h 1 K) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ y ∈ box d h, ‖jointHartley h K y‖ ≤ M) (z : ℂ)
    (hz : z ∉ jointHartley h K '' box d h) :
    let B := physicalMultiplier53 h (jointHartley h K) (joint_continuous h hh K hK).measurable M hM hb
    let T := hilbertTransport54 h hh B
    ∃ R : CoefficientL2 d →L[ℂ] CoefficientL2 d,
      (T-z • 1)*R = 1 ∧ R*(T-z • 1) = 1 ∧
      ∀ x : CoefficientL2 d,
        (completePhysicalUnitary .joint h hh (R x) : Frequency d → ℂ) =ᵐ[freqMeasure d h]
          fun y => (jointHartley h K y-z)⁻¹ * completePhysicalUnitary .joint h hh x y := by
  let A := jointHartley h K
  let U := completePhysicalUnitary (d:=d) .joint h hh
  let B := physicalMultiplier53 h A (joint_continuous h hh K hK).measurable M hM hb
  let T := hilbertTransport54 h hh B
  obtain ⟨δ,hδ,hgap⟩ := hartley_resolvent_gap_candidate h hh K hK z hz
  let C : Frequency d → ℂ := fun y => (A y-z)⁻¹
  have hc : Measurable C := ((joint_continuous h hh K hK).sub continuous_const).measurable.inv
  have hcB (y : Frequency d) (hy : y ∈ box d h) : ‖C y‖ ≤ δ⁻¹ := by
    dsimp [C]; rw [norm_inv]
    exact (inv_le_inv₀ (hδ.trans_le (hgap y hy)) hδ).2 (hgap y hy)
  let S := physicalMultiplier53 h C hc δ⁻¹ (by positivity) hcB
  let R := hilbertTransport54 h hh S
  have hR (x : CoefficientL2 d) : U (R x) = S (U x) := hilbertTransport54_apply h hh S x
  have hT (x : CoefficientL2 d) : U (T x) = B (U x) := hilbertTransport54_apply h hh B x
  have hinv (y : Frequency d) (hy : y ∈ box d h) : A y-z ≠ 0 :=
    norm_pos_iff.mp (hδ.trans_le (hgap y hy))
  refine ⟨R,?_,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    apply U.injective
    change U (T (R x)-z • R x) = U x
    rw [map_sub,map_smul,hT,hR]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (B (S (U x))) (z • S (U x)),
      Lp.coeFn_smul z (S (U x)),physicalMultiplier53_ae h A (joint_continuous h hh K hK).measurable M hM hb (S (U x)),
      physicalMultiplier53_ae h C hc δ⁻¹ (by positivity) hcB (U x),physical_ae_box_v41_candidate d h] with y h1 h2 h3 h4 hy
    change ((B (S (U x)) - z • S (U x)) : PhysicalL2 d h) y = (U x) y
    change (B (S (U x))) y = A y * (S (U x)) y at h3
    change (S (U x)) y = C y * (U x) y at h4
    rw [h1]; simp only [Pi.sub_apply]; rw [h2,h3]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [h4]
    dsimp only [C]
    rw [← sub_mul,← mul_assoc,mul_inv_cancel₀ (hinv y hy),one_mul]
  · apply ContinuousLinearMap.ext
    intro x
    apply U.injective
    change U (R (T x-z • x)) = U x
    rw [hR,map_sub,map_smul,hT]
    apply Lp.ext
    filter_upwards [physicalMultiplier53_ae h C hc δ⁻¹ (by positivity) hcB (B (U x)-z • U x),
      Lp.coeFn_sub (B (U x)) (z • U x),Lp.coeFn_smul z (U x),
      physicalMultiplier53_ae h A (joint_continuous h hh K hK).measurable M hM hb (U x),
      physical_ae_box_v41_candidate d h] with y h1 h2 h3 h4 hy
    change (S (B (U x)-z • U x)) y = (U x) y
    rw [h1,h2]; simp only [Pi.sub_apply]; rw [h3,h4]
    simp only [Pi.smul_apply,smul_eq_mul,C]
    rw [← sub_mul,← mul_assoc,inv_mul_cancel₀ (hinv y hy),one_mul]
  · intro x
    rw [hR]
    exact physicalMultiplier53_ae h C hc δ⁻¹ (by positivity) hcB (U x)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Spectral inclusion at every symbol value follows from approximate
 eigenvectors and the norm bound for any hypothetical bounded inverse. -/
theorem physical_spectrum_v54_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (K : Seq d) (hK : SeqMem h 1 K) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ y ∈ box d h, ‖jointHartley h K y‖ ≤ M) :
    spectrum ℂ (hilbertTransport54 h hh (physicalMultiplier53 h (jointHartley h K)
      (joint_continuous h hh K hK).measurable M hM hb)) = jointHartley h K '' box d h := by
  let A := jointHartley h K
  let U := completePhysicalUnitary (d:=d) .joint h hh
  let B := physicalMultiplier53 h A (joint_continuous h hh K hK).measurable M hM hb
  let T := hilbertTransport54 h hh B
  ext z
  change z ∈ spectrum ℂ T ↔ z ∈ A '' box d h
  constructor
  · intro hz
    by_contra hn
    obtain ⟨R,hR,hL,_⟩ := physical_resolvent_v54_candidate h hh K hK M hM hb z hn
    have he : (algebraMap ℂ (CoefficientL2 d →L[ℂ] CoefficientL2 d)) z - T = -(T-z • 1) := by
      apply ContinuousLinearMap.ext
      intro x; simp <;> abel
    have hu : IsUnit (T-z • 1) := ⟨⟨T-z • 1,R,hR,hL⟩,rfl⟩
    exact (spectrum.mem_iff.mp hz) (he.symm ▸ hu.neg)
  · rintro ⟨y,hy,rfl⟩
    apply spectrum.mem_iff.mpr
    intro hu
    obtain ⟨v,hv⟩ := hu
    let R : CoefficientL2 d →L[ℂ] CoefficientL2 d := ↑(v⁻¹)
    let ε := (2*(‖R‖+1))⁻¹
    have hRn : 0 ≤ ‖R‖ := norm_nonneg R
    have hp : 0 < 2 * (‖R‖ + 1) := by linarith
    have hε : 0 < ε := inv_pos.mpr hp
    obtain ⟨G,hG,herr⟩ := physical_approx_eigen_v53_candidate h hh A (joint_continuous h hh K hK) M hM hb y hy ε hε
    let x := U.symm G
    have hx : x ≠ 0 := by intro E; apply hG; simpa [x] using congrArg U E
    have hres : ‖T x-A y • x‖ ≤ ε*‖x‖ := by
      have hTx : U (T x) = B (U x) := hilbertTransport54_apply h hh B x
      have hxU : U x = G := U.apply_symm_apply G
      rw [← U.norm_map (T x-A y • x),map_sub,map_smul,hTx,hxU]
      rw [← U.norm_map x,hxU]
      exact herr
    have hL : R*((algebraMap ℂ (CoefficientL2 d →L[ℂ] CoefficientL2 d)) (A y)-T) = 1 := by
      rw [← hv]; simp [R]
    have hI : R (A y • x-T x) = x := by
      have J := congrArg (fun D : CoefficientL2 d →L[ℂ] CoefficientL2 d => D x) hL
      simpa using J
    have hnorm : ‖x‖ ≤ ‖R‖*(ε*‖x‖) := by
      calc
        ‖x‖ = ‖R (A y • x-T x)‖ := congrArg norm hI.symm
        _ ≤ ‖R‖*‖A y • x-T x‖ := R.le_opNorm _
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          rw [norm_sub_rev]
          exact hres
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have J : 1 ≤ ‖R‖*ε := by
      have Hle : (1 : ℝ)*‖x‖ ≤ (‖R‖*ε)*‖x‖ := by
        rw [one_mul,mul_assoc]
        exact hnorm
      by_contra H
      have Hlt : ‖R‖*ε < 1 := lt_of_not_ge H
      exact (not_lt_of_ge Hle) (mul_lt_mul_of_pos_right Hlt hxpos)
    change 1 ≤ ‖R‖ * (2*(‖R‖+1))⁻¹ at J
    rw [← div_eq_mul_inv,le_div_iff₀ hp] at J
    linarith

/-- Actual physical sequences are recovered after weighted coefficient transport. -/
theorem unweighted_weighted_v54_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 2 f) :
    unweightedCoefficients h (weightedCoefficients h hh f hf) = f := by
  funext n
  have hs : (Real.sqrt (h^d) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (pow_pos hh d)).ne'
  rw [unweightedCoefficients,weightedCoefficients_apply,← mul_assoc,inv_mul_cancel₀ hs,one_mul]

/-- Full source target for the printed spectral proposition. The unitary and
 coefficient normalization are the already defined physical ones. -/
def Targets.HartleySpectrumAll : Prop :=
  ∀ (d : ℕ) (h : ℝ) (hh : 0 < h) (K : Seq d), SeqMem h 1 K →
  ∃ T : CoefficientL2 d →L[ℂ] CoefficientL2 d,
    (∀ x, unweightedCoefficients h (T x) = convH h K (unweightedCoefficients h x)) ∧
    (∀ x : CoefficientL2 d,
      (completePhysicalUnitary .joint h hh (T x) : Frequency d → ℂ) =ᵐ[freqMeasure d h]
        fun y => jointHartley h K y * completePhysicalUnitary .joint h hh x y) ∧
    ContinuousLinearMap.adjoint T*T = T*ContinuousLinearMap.adjoint T ∧
    spectrum ℂ T = jointHartley h K '' box d h ∧
    ENNReal.ofReal ‖T‖ = freqNorm h ⊤ (jointHartley h K) ∧
    ∀ z ∉ spectrum ℂ T, ∃ R : CoefficientL2 d →L[ℂ] CoefficientL2 d,
      (T-z • 1)*R = 1 ∧ R*(T-z • 1) = 1 ∧
      ∀ x : CoefficientL2 d,
        (completePhysicalUnitary .joint h hh (R x) : Frequency d → ℂ) =ᵐ[freqMeasure d h]
          fun y => (jointHartley h K y-z)⁻¹*completePhysicalUnitary .joint h hh x y

theorem hartleySpectrumAll_v54_candidate : Targets.HartleySpectrumAll := by
  intro d h hh K hK
  let A := jointHartley h K
  let U := completePhysicalUnitary (d:=d) .joint h hh
  have ha : Continuous A := joint_continuous h hh K hK
  have hnon : (box d h).Nonempty := by
    refine ⟨0,⟨?_,?_⟩⟩
    · intro j; change -Real.pi/h ≤ 0; exact div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) hh.le
    · intro j; change 0 ≤ Real.pi/h; positivity
  obtain ⟨y,hy,hmax⟩ := (isCompact_Icc : IsCompact (box d h)).exists_isMaxOn hnon ha.norm.continuousOn
  let M := ‖A y‖
  have hM : 0 ≤ M := norm_nonneg _
  have hb (w : Frequency d) (hw : w ∈ box d h) : ‖A w‖ ≤ M := hmax hw
  let B := physicalMultiplier53 h A ha.measurable M hM hb
  let T := hilbertTransport54 h hh B
  have hconj (x : CoefficientL2 d) : U (T x) = B (U x) := hilbertTransport54_apply h hh B x
  have hpoint (x : CoefficientL2 d) : (U (T x) : Frequency d → ℂ) =ᵐ[freqMeasure d h]
      fun y => A y*U x y := by
    rw [hconj]; exact physicalMultiplier53_ae h A ha.measurable M hM hb (U x)
  have hs : spectrum ℂ T = A '' box d h := physical_spectrum_v54_candidate h hh K hK M hM hb
  refine ⟨T,?_,hpoint,?_,hs,?_,?_⟩
  · intro x
    let f := unweightedCoefficients h x
    have hf := unweightedCoefficients_mem_candidate h hh x
    obtain ⟨hg,E⟩ := joint_convolution_L2_v52_candidate h hh K f hK hf
    have H : U (weightedCoefficients h hh (convH h K f) hg) = U (T x) := by
      apply Lp.ext
      rw [hilbertTransform_of_mem _ _ _ _ hg,hilbertTransform_of_mem _ _ _ _ hf,
        weightedSynthesis,weightedSynthesis,weightedCoefficients_surjective_candidate] at E
      exact E.trans (hpoint x).symm
    rw [← U.injective H,unweighted_weighted_v54_candidate]
  · rw [hilbertTransport54_adjoint,← hilbertTransport54_mul,← hilbertTransport54_mul,
      physicalMultiplier54_normal h A ha M hM hb]
  · rw [hilbertTransport54_norm,physicalMultiplier53_exact_norm h hh A ha M hM hb]
  · intro z hz
    rw [hs] at hz
    exact physical_resolvent_v54_candidate h hh K hK M hM hb z hz

end Hartley
