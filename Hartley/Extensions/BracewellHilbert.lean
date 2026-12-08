import Hartley.Extensions.BracewellFinite

open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Hartley

/-- Multiplication by an everywhere bounded continuous function preserves the
physical square-integrable domain. -/
theorem bounded_frequency_mem_top_candidate {d : ℕ} (h : ℝ)
    (B : Frequency d → ℂ) (hB : Continuous B) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ y, ‖B y‖ ≤ M) : MemLp B ⊤ (freqMeasure d h) := by
  have hb' : ∀ y, ‖B y‖ ≤ max M 0 := by
    simpa only [max_eq_left hM] using hb
  refine ⟨hB.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_lt_top_of_ae_bound (Eventually.of_forall hb')

theorem fourier_mem_top_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (g : Seq d) (hg : SeqMem h 1 g) : MemLp (fourier h g) ⊤ (freqMeasure d h) := by
  have hs := seqMem_one_summable h hh g hg
  exact bounded_frequency_mem_top_candidate h _ (fourier_continuous h hh g hs)
    (h^d * ∑' n, ‖g n‖) (mul_nonneg (pow_nonneg hh.le _) (tsum_nonneg fun _ => norm_nonneg _))
    (fourier_l1_bound h hh g hs)

/-- Reflection of frequency data respects equivalence classes on the closed box. -/
theorem physical_neg_preserving_candidate (d : ℕ) (h : ℝ) :
    MeasurePreserving (Neg.neg : Frequency d → Frequency d) (freqMeasure d h) (freqMeasure d h) := by
  have pre : (Neg.neg : Frequency d → Frequency d) ⁻¹' box d h = box d h := by
    ext y
    change ((∀ j, -Real.pi/h ≤ -y j) ∧ (∀ j, -y j ≤ Real.pi/h)) ↔
      ((∀ j, -Real.pi/h ≤ y j) ∧ (∀ j, y j ≤ Real.pi/h))
    have E : -Real.pi/h = -(Real.pi/h) := by ring
    rw [E]
    constructor <;> rintro ⟨H,J⟩ <;> constructor <;> intro j
    · simpa only [neg_neg] using neg_le_neg (J j)
    · simpa only [neg_neg] using neg_le_neg (H j)
    · simpa only [neg_neg] using neg_le_neg (J j)
    · simpa only [neg_neg] using neg_le_neg (H j)
  have hm : Measurable (Neg.neg : Frequency d → Frequency d) := measurable_neg
  have hb : MeasurableSet (box d h) := isClosed_Icc.measurableSet
  have hv : Measure.map (Neg.neg : Frequency d → Frequency d) volume = volume := by
    first
    | exact (Measure.measurePreserving_neg (volume : Measure (Frequency d))).map_eq
    | -- Direct determinant calculation, as in physicalDilation_map_volume.
      classical
      let M : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun _ => -1)
      have hd : M.det = (-1 : ℝ)^d := by simp [M, Matrix.det_diagonal]
      have hn : M.det ≠ 0 := by rw [hd]; exact pow_ne_zero _ (by norm_num)
      have hfun : (Matrix.toLin' M : Frequency d → Frequency d) = Neg.neg := by
        funext y j
        change Matrix.toLin' M y j = -y j
        rw [Matrix.toLin'_apply]
        change (∑ k, M j k * y k) = -y j
        rw [Finset.sum_eq_single j]
        · simp [M]
        · intro k _ hk
          rw [show M j k = 0 from Matrix.diagonal_apply_ne _ hk.symm, zero_mul]
        · simp
      have H := Real.map_matrix_volume_pi_eq_smul_volume_pi hn
      rw [hfun, hd] at H
      simpa [abs_inv, abs_pow] using H
  have H : Measure.map (Neg.neg : Frequency d → Frequency d)
      (volume.restrict (box d h)) = (Measure.map Neg.neg volume).restrict (box d h) := by
    rw [Measure.restrict_map hm hb, pre]
  refine ⟨hm, ?_⟩
  unfold freqMeasure
  rw [Measure.map_smul, H, hv]

/-- Unnormalized Fourier coefficient kernels have modulus one. -/
theorem inverse_character_integrable_candidate {d : ℕ} (h : ℝ)
    (G : Frequency d → ℂ) (hG : Integrable G (freqMeasure d h)) (n : Lattice d) :
    Integrable (fun y => G y * fourierKernel (-(phase h n y))) (freqMeasure d h) := by
  apply hG.mono (hG.aestronglyMeasurable.mul
    (fourierKernel_continuous.comp (phase_continuous h n).neg).aestronglyMeasurable)
  exact Eventually.of_forall fun y => by simp [norm_mul,fourierKernel_norm]

/-- Coefficients of a product with an absolutely convergent Fourier series.
The dominating function is |G| times the summable sequence of coefficients. -/
theorem inverse_fourier_multiplier_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (G : Frequency d → ℂ) (hG : Integrable G (freqMeasure d h))
    (g : Seq d) (hg : SeqMem h 1 g) :
    inverseFourier h (fun y => G y * fourier h g y) = convF h g (inverseFourier h G) := by
  funext n
  let U : Lattice d → Frequency d → ℂ := fun m y => g m * (G y * fourierKernel (-(phase h (n-m) y)))
  have hU (m : Lattice d) : Integrable (U m) (freqMeasure d h) :=
    (inverse_character_integrable_candidate h G hG (n-m)).const_mul _
  have hsum : Summable (fun m => ∫ y, ‖U m y‖ ∂freqMeasure d h) := by
    have E : (fun m => ∫ y, ‖U m y‖ ∂freqMeasure d h) =
        fun m => ‖g m‖ * ∫ y, ‖G y‖ ∂freqMeasure d h := by
      funext m
      simp only [U,norm_mul,fourierKernel_norm,mul_one,integral_const_mul]
    rw [E]
    exact (seqMem_one_summable h hh g hg).mul_right _
  have E (y : Frequency d) : (G y * fourier h g y) * fourierKernel (-(phase h n y)) =
      (h:ℂ)^d * ∑' m, U m y := by
    unfold fourier
    calc
      _ = (h:ℂ)^d * ((∑' m, g m * fourierKernel (phase h m y)) *
          (G y * fourierKernel (-(phase h n y)))) := by ring
      _ = _ := by
        rw [← tsum_mul_right]
        congr 1
        apply tsum_congr
        intro m
        have K : fourierKernel (phase h m y) * fourierKernel (-(phase h n y)) =
            fourierKernel (-(phase h (n-m) y)) := by
          rw [← fourierKernel_add]
          congr 1
          rw [sub_eq_add_neg,phase_add_lattice,phase_neg_lattice]
          ring
        dsimp [U]
        calc
          _ = g m * G y * (fourierKernel (phase h m y) * fourierKernel (-(phase h n y))) := by ring
          _ = _ := by rw [K]; ring
  unfold inverseFourier convF
  simp_rw [E]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hU hsum]
  congr 1
  apply tsum_congr
  intro m
  exact integral_const_mul _ _

/-- Two L² vectors with identical inverse coefficients coincide. -/
theorem synthesis_eq_of_inverse_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ) (hh : 0 < h)
    (G K : PhysicalL2 d h) (H : physicalInverse k h G = physicalInverse k h K) : G = K := by
  obtain ⟨hg,Eg⟩ := physicalInverse_mem_and_right_candidate k h hh G
  obtain ⟨hk,Ek⟩ := physicalInverse_mem_and_right_candidate k h hh K
  calc
    G = weightedSynthesis k h hh (physicalInverse k h G) hg := Eg.symm
    _ = weightedSynthesis k h hh (physicalInverse k h K) hk := by congr 1
    _ = K := Ek

/-- Actual l² × l¹ Young closure, needed for the mixed-domain transform. -/
theorem fourier_conv_mem_two_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f g : Seq d) (hf : SeqMem h 2 f) (hg : SeqMem h 1 g) : SeqMem h 2 (convF h f g) := by
  have ha : Targets.YoungAdmissible 2 1 2 := by norm_num [Targets.YoungAdmissible] <;> ac_rfl
  exact ⟨(measurable_of_countable _).aestronglyMeasurable,
    (fourier_young_bound h hh 2 1 2 ha f g hf hg).trans_lt (ENNReal.mul_lt_top hf.2 hg.2)⟩

theorem fourier_hilbert_multiplier_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f g : Seq d) (hf : SeqMem h 2 f) (hg : SeqMem h 1 g) :
    (hilbertTransform .fourier h hh (convF h f g)) =ᵐ[freqMeasure d h]
      fun y => hilbertTransform .fourier h hh f y * fourier h g y := by
  let G : PhysicalL2 d h := weightedSynthesis .fourier h hh f hf
  have hM : MemLp (fun y => G y * fourier h g y) 2 (freqMeasure d h) := by
    exact (fourier_mem_top_candidate h hh g hg).mul' (Lp.memLp G)
      (hpqr := ⟨by simp⟩)
  let K : PhysicalL2 d h := hM.toLp (fun y => G y * fourier h g y)
  have hK : (K : Frequency d → ℂ) =ᵐ[freqMeasure d h] (fun y => G y * fourier h g y) :=
    MemLp.coeFn_toLp hM
  have hInv : physicalInverse .fourier h K = convF h f g := by
    rw [physicalInverse_fourier_candidate]
    have E : inverseFourier h K = inverseFourier h (fun y => G y * fourier h g y) := by
      funext n
      apply integral_congr_ae
      filter_upwards [hK] with y hy
      exact congrArg (fun z : ℂ => z * fourierKernel (-(phase h n y))) hy
    rw [E,inverse_fourier_multiplier_candidate h hh G (physicalL2_integrable_candidate h hh G) g hg,
      ← physicalInverse_fourier_candidate, weightedSynthesis_inverse_candidate,
      convF_comm_series]
  have hc := fourier_conv_mem_two_candidate h hh f g hf hg
  have hEq : weightedSynthesis .fourier h hh (convF h f g) hc = K := by
    apply synthesis_eq_of_inverse_candidate .fourier h hh
    rw [weightedSynthesis_inverse_candidate,hInv]
  rw [hilbertTransform_of_mem _ _ _ _ hc,hilbertTransform_of_mem _ _ _ _ hf,hEq]
  exact hK

/-- Reflection of an L² Fourier representative has reflected inverse coefficients. -/
theorem inverse_fourier_reflect_frequency_candidate {d : ℕ} (h : ℝ)
    (G : Frequency d → ℂ) (hG : AEStronglyMeasurable G (freqMeasure d h)) :
    inverseFourier h (fun y => G (-y)) = reflect (inverseFourier h G) := by
  funext n
  change (∫ y, G (-y)*fourierKernel (-(phase h n y)) ∂freqMeasure d h) =
    ∫ y, G y*fourierKernel (-(phase h (-n) y)) ∂freqMeasure d h
  let T : Frequency d → ℂ := fun y => G y*fourierKernel (-(phase h (-n) y))
  have E : (fun y => G (-y)*fourierKernel (-(phase h n y))) = T ∘ Neg.neg := by
    funext y; simp [T,phase_neg_lattice,phase_neg_frequency]
  rw [E]
  exact (physical_neg_preserving_candidate d h).integral_comp
    (MeasurableEquiv.neg (Frequency d)).measurableEmbedding T

/-- The L² extension of the pointwise relation Hf = a Ff + b Ff(-·).
Proved by inverse coefficients, not by assuming pointwise series convergence. -/
theorem joint_hilbert_frequency_mix_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 2 f) :
    hilbertTransform .joint h hh f =ᵐ[freqMeasure d h]
      fun y => a*hilbertTransform .fourier h hh f y+b*hilbertTransform .fourier h hh f (-y) := by
  let G : PhysicalL2 d h := weightedSynthesis .fourier h hh f hf
  have hr : MemLp (fun y => G (-y)) 2 (freqMeasure d h) :=
    (Lp.memLp G).comp_measurePreserving (physical_neg_preserving_candidate d h)
  have hm : MemLp (fun y => a*G y+b*G (-y)) 2 (freqMeasure d h) := by
    simpa [Pi.add_apply,Pi.smul_apply,smul_eq_mul] using ((Lp.memLp G).const_smul a).add (hr.const_smul b)
  let K : PhysicalL2 d h := hm.toLp (fun y => a*G y+b*G (-y))
  have hK : (K : Frequency d → ℂ) =ᵐ[freqMeasure d h] (fun y => a*G y+b*G (-y)) :=
    MemLp.coeFn_toLp hm
  have hI : physicalInverse .fourier h K = phi f := by
    rw [physicalInverse_fourier_candidate]
    funext n
    have E : inverseFourier h K n = inverseFourier h (fun y => a*G y+b*G (-y)) n := by
      apply integral_congr_ae
      filter_upwards [hK] with y hy
      exact congrArg (fun z : ℂ => z * fourierKernel (-(phase h n y))) hy
    rw [E]
    have hi := physicalL2_integrable_candidate h hh G
    letI : IsFiniteMeasure (freqMeasure d h) := ⟨by rw [physical_frequency_mass_candidate d h hh]; exact ENNReal.ofReal_lt_top⟩
    have hir : Integrable (fun y => G (-y)) (freqMeasure d h) := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hr
    have J : inverseFourier h (fun y => a*G y+b*G (-y)) n =
        a*inverseFourier h G n+b*inverseFourier h (fun y => G (-y)) n := by
      unfold inverseFourier
      simp_rw [add_mul,mul_assoc]
      rw [integral_add ((inverse_character_integrable_candidate h G hi n).const_mul a)
        ((inverse_character_integrable_candidate h _ hir n).const_mul b),integral_const_mul,integral_const_mul]
    rw [J,inverse_fourier_reflect_frequency_candidate h G (Lp.memLp G).1,← physicalInverse_fourier_candidate,
      weightedSynthesis_inverse_candidate] <;> rfl
  have H : weightedSynthesis .fourier h hh (phi f) (reflection_mem_two h hh f hf).1 = K := by
    apply synthesis_eq_of_inverse_candidate .fourier h hh
    rw [weightedSynthesis_inverse_candidate,hI]
  rw [hilbertTransform_of_mem _ _ _ _ hf,hilbertTransform_of_mem _ _ _ _ hf,
    joint_hilbert_operator_candidate h hh f hf,H]
  exact hK

/-- Recover the Fourier representative from the mixed Hartley representative. -/
theorem fourier_hilbert_from_joint_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 2 f) :
    hilbertTransform .fourier h hh f =ᵐ[freqMeasure d h]
      fun y => b*hilbertTransform .joint h hh f y+a*hilbertTransform .joint h hh f (-y) := by
  have H := joint_hilbert_frequency_mix_candidate h hh f hf
  have J := (physical_neg_preserving_candidate d h).quasiMeasurePreserving.ae H
  filter_upwards [H,J] with y hy hz
  change hilbertTransform .joint h hh f (-y) = _ at hz
  rw [hy,hz,neg_neg]
  symm
  calc
    _ = (2*a*b)*hilbertTransform .fourier h hh f y + (a*a+b*b)*hilbertTransform .fourier h hh f (-y) := by ring
    _ = _ := by rw [coeff_twice_prod,coeff_sq_sum]; ring

/-- Remaining printed Bracewell clause on the full l² × l¹ domain. -/
theorem bracewell_hilbert_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f g : Seq d) (hf : SeqMem h 2 f) (hg : SeqMem h 1 g) :
    hilbertTransform .joint h hh (convF h f g) =ᵐ[freqMeasure d h]
      fun y => bracewell (hilbertTransform .joint h hh f y) (hilbertTransform .joint h hh f (-y))
        (jointHartley h g y) (jointHartley h g (-y)) := by
  have hc := fourier_conv_mem_two_candidate h hh f g hf hg
  have M := joint_hilbert_frequency_mix_candidate h hh _ hc
  have P := fourier_hilbert_multiplier_candidate h hh f g hf hg
  have R := fourier_hilbert_from_joint_candidate h hh f hf
  have negP := (physical_neg_preserving_candidate d h).quasiMeasurePreserving.ae P
  have negR := (physical_neg_preserving_candidate d h).quasiMeasurePreserving.ae R
  filter_upwards [M,P,R,negP,negR] with y hM hP hR hNP hNR
  change hilbertTransform .fourier h hh (convF h f g) (-y) = _ at hNP
  change hilbertTransform .fourier h hh f (-y) = _ at hNR
  rw [hM,hP,hNP,hR,hNR,neg_neg,fourier_from_joint h hh g hg y,
    fourier_from_joint h hh g hg (-y),neg_neg]
  simpa [add_comm,mul_comm,mul_left_comm,mul_assoc] using
    bracewell_conversion (hilbertTransform .joint h hh f y) (hilbertTransform .joint h hh f (-y))
      (jointHartley h g y) (jointHartley h g (-y))

def Targets.BracewellAll : Prop := Targets.BracewellFiniteAll ∧
  ∀ (d : ℕ) (h : ℝ) (hh : 0 < h) (f g : Seq d), SeqMem h 2 f → SeqMem h 1 g →
    hilbertTransform .joint h hh (convF h f g) =ᵐ[freqMeasure d h]
      fun y => bracewell (hilbertTransform .joint h hh f y) (hilbertTransform .joint h hh f (-y))
        (jointHartley h g y) (jointHartley h g (-y))

theorem bracewellAll_candidate : Targets.BracewellAll :=
  ⟨bracewellFiniteAll_candidate,fun _ => bracewell_hilbert_candidate⟩

example : Targets.BracewellAll := bracewellAll_candidate
end Hartley
