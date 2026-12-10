import Hartley.Extensions.HartleyMultiplierFull
import Hartley.InfinityCompression
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology InnerProductSpace
namespace Hartley

/-! V53. Localization in the true physical frequency measure. The construction
uses actual Lp elements, not point evaluation on equivalence classes. -/

def physicalOpenBox53 (d : ℕ) (h : ℝ) : Set (Frequency d) :=
  ⋂ j : Fin d, (fun y : Frequency d => y j) ⁻¹' Ioo (-Real.pi/h) (Real.pi/h)

theorem physicalOpenBox53_open (d : ℕ) (h : ℝ) : IsOpen (physicalOpenBox53 d h) := by
  unfold physicalOpenBox53
  exact isOpen_iInter_of_finite (fun j => isOpen_Ioo.preimage (continuous_apply j))

theorem physicalOpenBox53_subset (d : ℕ) (h : ℝ) : physicalOpenBox53 d h ⊆ box d h := by
  intro y hy
  simp only [physicalOpenBox53,mem_iInter,mem_preimage,mem_Ioo] at hy
  exact ⟨fun j => (hy j).1.le,fun j => (hy j).2.le⟩

/-- Every open neighbourhood of any point of the closed physical box has
positive physical measure, including points on its boundary. -/
theorem physical_neighborhood_positive_v53_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (U : Set (Frequency d)) (hU : IsOpen U) (y : Frequency d) (hy : y ∈ box d h)
    (hyU : y ∈ U) : 0 < freqMeasure d h U := by
  let f : ℝ → Frequency d := fun t j => t*y j
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hyf : f 1 = y := by funext j; simp [f]
  have hin (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : f t ∈ physicalOpenBox53 d h := by
    simp only [physicalOpenBox53,mem_iInter,mem_preimage,mem_Ioo]
    have hp : 0 < Real.pi/h := div_pos Real.pi_pos hh
    intro j
    have hl : -Real.pi/h ≤ y j := hy.1 j
    have hu : y j ≤ Real.pi/h := hy.2 j
    constructor
    · calc
        -Real.pi/h < t*(-Real.pi/h) := by
          simpa only [one_mul, ← neg_div] using
            (mul_lt_mul_of_neg_right ht.2 (neg_lt_zero.mpr hp))
        _ ≤ f t j := mul_le_mul_of_nonneg_left hl ht.1.le
    · calc
        f t j ≤ t*(Real.pi/h) := mul_le_mul_of_nonneg_left hu ht.1.le
        _ < Real.pi/h := by
          simpa only [one_mul] using (mul_lt_mul_of_pos_right ht.2 hp)
  have he : ∃ t ∈ Ioo (0:ℝ) 1, f t ∈ U := by
    by_contra! H
    have hs : Ioo (0:ℝ) 1 ⊆ f ⁻¹' Uᶜ := fun t ht => H t ht
    have hc := closure_minimal hs (hU.isClosed_compl.preimage hf)
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at hc
    have J := hc (show (1:ℝ) ∈ Icc 0 1 by norm_num)
    change f 1 ∉ U at J
    exact J (by rw [hyf]; exact hyU)
  obtain ⟨t,ht,hft⟩ := he
  let V := U ∩ physicalOpenBox53 d h
  have hv : IsOpen V := hU.inter (physicalOpenBox53_open d h)
  have hvsub : V ⊆ box d h := fun x hx => physicalOpenBox53_subset d h hx.2
  have hp : 0 < (volume : Measure (Frequency d)) V :=
    hv.measure_pos volume ⟨f t,hft,hin t ht⟩
  have hm : 0 < freqMeasure d h V := by
    unfold freqMeasure
    rw [Measure.smul_apply,Measure.restrict_apply hv.measurableSet,
      Set.inter_eq_left.mpr hvsub,smul_eq_mul]
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (by positivity), hp⟩
  exact hm.trans_le (measure_mono (fun x hx => hx.1))

/-- Pointwise maxima of continuous symbols cannot hide on null boundary sets. -/
theorem physical_top_ge_v53_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (A : Frequency d → ℂ) (hA : Continuous A) (y : Frequency d) (hy : y ∈ box d h) :
    ENNReal.ofReal ‖A y‖ ≤ freqNorm h ⊤ A := by
  by_contra! H
  let V := {x | freqNorm h ⊤ A < ENNReal.ofReal ‖A x‖}
  have hv : IsOpen V := isOpen_lt continuous_const (ENNReal.continuous_ofReal.comp hA.norm)
  have hpos := physical_neighborhood_positive_v53_candidate h hh V hv y hy H
  have hz : freqMeasure d h V = 0 := by
    simpa only [V,freqNorm,eLpNorm_exponent_top,ofReal_norm_eq_enorm] using
      (meas_eLpNormEssSup_lt (μ := freqMeasure d h) (f := A))
  rw [hz] at hpos
  exact (lt_irrefl 0) hpos

/-- A measurable bounded symbol gives an actual L² multiplication map. -/
theorem physicalMul_mem_v53_candidate {d : ℕ} (h : ℝ) (A : Frequency d → ℂ)
    (ha : Measurable A) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ y ∈ box d h, ‖A y‖ ≤ M) (G : PhysicalL2 d h) :
    MemLp (fun y => A y*G y) 2 (freqMeasure d h) :=
  ⟨ha.aestronglyMeasurable.mul (Lp.memLp G).1,
    (physical_multiplier_bound_v41_candidate h A G M hM hb).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp G).2)⟩

noncomputable def physicalMulVector53 {d : ℕ} (h : ℝ) (A : Frequency d → ℂ)
    (ha : Measurable A) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ y ∈ box d h, ‖A y‖ ≤ M) (G : PhysicalL2 d h) : PhysicalL2 d h :=
  (physicalMul_mem_v53_candidate h A ha M hM hb G).toLp _

theorem physicalMulVector53_ae {d : ℕ} (h : ℝ) (A : Frequency d → ℂ)
    (ha : Measurable A) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ y ∈ box d h, ‖A y‖ ≤ M) (G : PhysicalL2 d h) :
    physicalMulVector53 h A ha M hM hb G =ᵐ[freqMeasure d h] fun y => A y*G y :=
  MemLp.coeFn_toLp _

theorem physicalMulVector53_norm {d : ℕ} (h : ℝ) (A : Frequency d → ℂ)
    (ha : Measurable A) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ y ∈ box d h, ‖A y‖ ≤ M) (G : PhysicalL2 d h) :
    ‖physicalMulVector53 h A ha M hM hb G‖ ≤ M*‖G‖ := by
  have H := physical_multiplier_bound_v41_candidate h A G M hM hb
  unfold freqNorm at H
  rw [← eLpNorm_congr_ae (physicalMulVector53_ae h A ha M hM hb G)] at H
  rw [← Lp.enorm_def,← Lp.enorm_def,← ofReal_norm_eq_enorm,← ofReal_norm_eq_enorm,
    ← ENNReal.ofReal_mul hM] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (norm_nonneg _))).mp H

noncomputable def physicalMultiplier53 {d : ℕ} (h : ℝ) (A : Frequency d → ℂ)
    (ha : Measurable A) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ y ∈ box d h, ‖A y‖ ≤ M) : PhysicalL2 d h →L[ℂ] PhysicalL2 d h :=
  ({ toFun := physicalMulVector53 h A ha M hM hb
     map_add' := by
       intro G J
       apply Lp.ext
       filter_upwards [physicalMulVector53_ae h A ha M hM hb (G+J),
         physicalMulVector53_ae h A ha M hM hb G,physicalMulVector53_ae h A ha M hM hb J,
         Lp.coeFn_add G J,Lp.coeFn_add (physicalMulVector53 h A ha M hM hb G)
           (physicalMulVector53 h A ha M hM hb J)] with y h1 h2 h3 h4 h5
       simp only [Pi.add_apply] at h4 h5
       rw [h1,h5,h2,h3,h4,mul_add]
     map_smul' := by
       intro c G
       apply Lp.ext
       filter_upwards [physicalMulVector53_ae h A ha M hM hb (c • G),
         physicalMulVector53_ae h A ha M hM hb G,Lp.coeFn_smul c G,
         Lp.coeFn_smul c (physicalMulVector53 h A ha M hM hb G)] with y h1 h2 h3 h4
       simp only [Pi.smul_apply,smul_eq_mul] at h3 h4
       rw [h1]
       change A y * (c • G : PhysicalL2 d h) y =
         (c • physicalMulVector53 h A ha M hM hb G : PhysicalL2 d h) y
       rw [h4,h2,h3]
       ring } : PhysicalL2 d h →ₗ[ℂ] PhysicalL2 d h).mkContinuous M
     (physicalMulVector53_norm h A ha M hM hb)

theorem physicalMultiplier53_ae {d : ℕ} (h : ℝ) (A : Frequency d → ℂ)
    (ha : Measurable A) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ y ∈ box d h, ‖A y‖ ≤ M) (G : PhysicalL2 d h) :
    physicalMultiplier53 h A ha M hM hb G =ᵐ[freqMeasure d h] fun y => A y*G y :=
  physicalMulVector53_ae h A ha M hM hb G

/-- Nonzero localized L² witness on any measurable positive-measure set. -/
theorem physical_indicator_v53_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (V : Set (Frequency d)) (hv : MeasurableSet V) (hp : 0 < freqMeasure d h V) :
    ∃ G : PhysicalL2 d h, G ≠ 0 ∧
      (G : Frequency d → ℂ) =ᵐ[freqMeasure d h] V.indicator (fun _ => (1:ℂ)) := by
  classical
  letI : IsFiniteMeasure (freqMeasure d h) :=
    ⟨by rw [physical_frequency_mass_candidate d h hh]; exact ENNReal.ofReal_lt_top⟩
  let F := V.indicator (fun _ : Frequency d => (1:ℂ))
  have hf : MemLp F 2 (freqMeasure d h) := by
    apply MemLp.of_bound (C := 1)
    · exact (measurable_const.indicator hv).aestronglyMeasurable
    · exact Eventually.of_forall (fun y => by by_cases H : y ∈ V <;> simp [F,H])
  let G := hf.toLp F
  have he : (G : Frequency d → ℂ) =ᵐ[freqMeasure d h] F := MemLp.coeFn_toLp hf
  refine ⟨G,?_,he⟩
  intro H
  have H0 : F =ᵐ[freqMeasure d h] 0 := by
    rw [H] at he
    exact he.symm.trans (Lp.coeFn_zero ℂ 2 (freqMeasure d h))
  have H1 : ∀ᵐ y ∂freqMeasure d h, y ∉ V := by
    filter_upwards [H0] with y hy
    intro hyV
    simp [F,Set.indicator_of_mem hyV] at hy
  have hz : freqMeasure d h V = 0 := by simpa [ae_iff] using H1
  exact hp.ne' hz

/-- Localized test with small residual for every point of the symbol range. -/
theorem physical_approx_eigen_v53_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (A : Frequency d → ℂ) (ha : Continuous A) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ y ∈ box d h, ‖A y‖ ≤ M) (y₀ : Frequency d) (hy : y₀ ∈ box d h)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ G : PhysicalL2 d h, G ≠ 0 ∧
      ‖physicalMultiplier53 h A ha.measurable M hM hb G - A y₀ • G‖ ≤ ε*‖G‖ := by
  let V := {y | ‖A y-A y₀‖ < ε}
  have hV : IsOpen V := isOpen_lt (ha.sub continuous_const).norm continuous_const
  have hp := physical_neighborhood_positive_v53_candidate h hh V hV y₀ hy (by simpa [V] using hε)
  obtain ⟨G,hG,hGe⟩ := physical_indicator_v53_candidate h hh V hV.measurableSet hp
  refine ⟨G,hG,?_⟩
  let B := physicalMultiplier53 h A ha.measurable M hM hb G - A y₀ • G
  have H : eLpNorm B 2 (freqMeasure d h) ≤ eLpNorm (fun y => (ε:ℂ)*G y) 2 (freqMeasure d h) := by
    apply eLpNorm_mono_ae
    filter_upwards [Lp.coeFn_sub (physicalMultiplier53 h A ha.measurable M hM hb G) (A y₀ • G),
      physicalMultiplier53_ae h A ha.measurable M hM hb G,Lp.coeFn_smul (A y₀) G,hGe] with y h1 h2 h3 h4
    change ‖B y‖ ≤ ‖(ε:ℂ)*G y‖
    have E : B y = (A y-A y₀)*G y := by
      calc
        B y = (physicalMultiplier53 h A ha.measurable M hM hb G) y - (A y₀ • G : PhysicalL2 d h) y := by
          simpa only [Pi.sub_apply] using h1
        _ = (A y-A y₀)*G y := by
          rw [h2,h3]
          simp only [Pi.smul_apply,smul_eq_mul,sub_mul]
    rw [E,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε]
    by_cases hyV : y ∈ V
    · exact mul_le_mul_of_nonneg_right (le_of_lt hyV) (norm_nonneg _)
    · have hz : G y = 0 := by simpa [Set.indicator_of_notMem hyV] using h4
      simp [hz]
  have E : eLpNorm (fun y => (ε:ℂ)*G y) 2 (freqMeasure d h) =
      ENNReal.ofReal ε*eLpNorm G 2 (freqMeasure d h) := by
    simpa [Pi.smul_apply,smul_eq_mul,← ofReal_norm_eq_enorm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε] using
      (eLpNorm_const_smul (ε:ℂ) (G : Frequency d → ℂ) 2 (freqMeasure d h))
  rw [E,← Lp.enorm_def,← Lp.enorm_def,← ofReal_norm_eq_enorm,← ofReal_norm_eq_enorm,
    ← ENNReal.ofReal_mul hε.le] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hε.le (norm_nonneg _))).mp H

/-- Every symbol value is bounded by the actual multiplier operator norm. -/
theorem physicalMultiplier53_lower {d : ℕ} (h : ℝ) (hh : 0 < h)
    (A : Frequency d → ℂ) (ha : Continuous A) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ y ∈ box d h, ‖A y‖ ≤ M) (y : Frequency d) (hy : y ∈ box d h) :
    ‖A y‖ ≤ ‖physicalMultiplier53 h A ha.measurable M hM hb‖ := by
  let T := physicalMultiplier53 h A ha.measurable M hM hb
  by_contra! H
  let ε := (‖A y‖-‖T‖)/2
  have hp : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨G,hG,herr⟩ := physical_approx_eigen_v53_candidate h hh A ha M hM hb y hy ε hp
  have hn := norm_pos_iff.mpr hG
  have H1 : ‖A y‖*‖G‖ ≤ ‖T G‖+‖T G-A y • G‖ := by
    rw [← norm_smul]
    calc
      ‖A y • G‖ = ‖T G-(T G-A y • G)‖ := by congr 1 <;> abel
      _ ≤ _ := norm_sub_le _ _
  have H2 := T.le_opNorm G
  have H3 : ‖A y‖*‖G‖ ≤ (‖T‖+ε)*‖G‖ := by
    rw [add_mul]; exact H1.trans (add_le_add H2 herr)
  have H4 : ‖A y‖ ≤ ‖T‖+ε := by
    by_contra! Hlt
    exact (not_lt_of_ge H3) (mul_lt_mul_of_pos_right Hlt hn)
  dsimp [ε] at H4
  linarith

/-- Exact norm in the manuscript's essential-supremum normalization. -/
theorem physicalMultiplier53_exact_norm {d : ℕ} (h : ℝ) (hh : 0 < h)
    (A : Frequency d → ℂ) (ha : Continuous A) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ y ∈ box d h, ‖A y‖ ≤ M) :
    ENNReal.ofReal ‖physicalMultiplier53 h A ha.measurable M hM hb‖ = freqNorm h ⊤ A := by
  let T := physicalMultiplier53 h A ha.measurable M hM hb
  have hfin : freqNorm h ⊤ A ≤ ENNReal.ofReal M := by
    rw [freqNorm,eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [physical_ae_box_v41_candidate d h] with y hy
    rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hb y hy)
  have ht : freqNorm h ⊤ A ≠ ⊤ := ne_of_lt (hfin.trans_lt ENNReal.ofReal_lt_top)
  let m := (freqNorm h ⊤ A).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hmB (y : Frequency d) (hy : y ∈ box d h) : ‖A y‖ ≤ m := by
    have H := physical_top_ge_v53_candidate h hh A ha y hy
    rw [← ENNReal.ofReal_toReal ht] at H
    exact (ENNReal.ofReal_le_ofReal_iff hm).mp H
  apply le_antisymm
  · rw [← ENNReal.ofReal_toReal ht]
    apply ENNReal.ofReal_le_ofReal
    apply T.opNorm_le_bound hm
    intro G
    have E : T G = physicalMulVector53 h A ha.measurable m hm hmB G := by
      apply Lp.ext
      exact (physicalMultiplier53_ae h A ha.measurable M hM hb G).trans
        (physicalMulVector53_ae h A ha.measurable m hm hmB G).symm
    rw [E]
    exact physicalMulVector53_norm h A ha.measurable m hm hmB G
  · rw [freqNorm,eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [physical_ae_box_v41_candidate d h] with y hy
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (physicalMultiplier53_lower h hh A ha M hM hb y hy)

end Hartley
