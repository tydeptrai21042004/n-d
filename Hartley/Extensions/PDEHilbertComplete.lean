import Hartley.Extensions.WaveSeries
import Hartley.Extensions.HeatFrequencyNorm

open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Hartley

/-- Plancherel and the actual l2 times l1 convolution multiplier. -/
theorem convolution_L2_multiplier_norm_v49_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f k : Seq d) (hf : SeqMem h 2 f) (hk : SeqMem h 1 k) :
    seqNorm h 2 (convF h f k) = freqNorm h 2 (fun y => hilbertTransform .fourier h hh f y * fourier h k y) := by
  have hm := fourier_conv_mem_two_candidate h hh f k hf hk
  calc
    _ = freqNorm h 2 (hilbertTransform .fourier h hh (convF h f k)) := by
      rw [hilbertTransform_of_mem _ _ _ _ hm,weightedSynthesis_norm_candidate]
    _ = _ := eLpNorm_congr_ae (fourier_hilbert_multiplier_candidate h hh f k hf hk)

/-- Sharp multiplier bound on the full l2 domain; no assumption of finite support. -/
theorem convolution_L2_bound_v49_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f k : Seq d) (hf : SeqMem h 2 f) (hk : SeqMem h 1 k)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ y ∈ box d h, ‖fourier h k y‖ ≤ M) :
    seqNorm h 2 (convF h k f) ≤ ENNReal.ofReal M * seqNorm h 2 f := by
  rw [convF_comm_series h k f,convolution_L2_multiplier_norm_v49_candidate h hh f k hf hk]
  have H := physical_multiplier_bound_v41_candidate h (fourier h k) (hilbertTransform .fourier h hh f) M hM hb
  rw [hilbertTransform_of_mem _ _ _ _ hf,weightedSynthesis_norm_candidate] at H
  rw [hilbertTransform_of_mem _ _ _ _ hf]
  rw [show (fun y => weightedSynthesis .fourier h hh f hf y * fourier h k y) =
    (fun y => fourier h k y * weightedSynthesis .fourier h hh f hf y) by funext y; ring]
  exact H

/-- The paper's improved l2 wave estimate, independent of the l1 hyperbolic bound. -/
theorem waveSolution_L2_v49_candidate {d : ℕ} (h c t : ℝ) (hh : 0 < h) (hc : 0 < c)
    (ht : 0 ≤ t) (hd : 0 < d) (f g : Seq d) (hf : SeqMem h 2 f) (hg : SeqMem h 2 g) :
    SeqMem h 2 (waveSolution h c f g t) ∧
    seqNorm h 2 (waveSolution h c f g t) ≤ seqNorm h 2 f + ENNReal.ofReal t * seqNorm h 2 g := by
  have K := waveKernel_properties_v47_candidate (d:=d) h c t hh hc ht hd
  have A := convolution_L2_bound_v49_candidate h hh f (waveCosKernel h c t) hf K.1.1 1 (by norm_num)
    (fun y _ => by rw [K.1.2.2]; exact wave_cos_symbol_bound h c t y)
  have B := convolution_L2_bound_v49_candidate h hh g (waveSinKernel h c t) hg K.2.1 t ht
    (fun y _ => by rw [K.2.2.2]; exact wave_sin_symbol_bound h c t hc ht y)
  unfold waveSolution
  constructor
  · rw [convF_comm_series h (waveCosKernel h c t) f,convF_comm_series h (waveSinKernel h c t) g]
    exact (fourier_conv_mem_two_candidate h hh f _ hf K.1.1).add (fourier_conv_mem_two_candidate h hh g _ hg K.2.1)
  · apply (seqNorm_add_bound h 2 (by norm_num) _ _).trans
    simp only [ENNReal.ofReal_one,one_mul] at A
    exact add_le_add A B

/-- The heat multiplier also supplies the lower contraction estimate on l2. -/
theorem heatKernel_L2_two_sided_v49_candidate {d : ℕ} (h t : ℝ) (hh : 0 < h) (ht : 0 ≤ t)
    (f : Seq d) (hf : SeqMem h 2 f) :
    ENNReal.ofReal (Real.exp (-4*(d:ℝ)*t/h^2))*seqNorm h 2 f ≤ seqNorm h 2 (convF h f (heatKernel h t)) ∧
    seqNorm h 2 (convF h f (heatKernel h t)) ≤ seqNorm h 2 f := by
  obtain ⟨hk,F⟩ := heatKernel_mem_symbol_v45_candidate (d:=d) h t hh ht
  rw [convolution_L2_multiplier_norm_v49_candidate h hh f _ hf hk,F]
  have H := heat_frequency_two_sided_candidate h t ht (weightedSynthesis .fourier h hh f hf)
  rw [weightedSynthesis_norm_candidate] at H
  rw [hilbertTransform_of_mem _ _ _ _ hf]
  rw [show (fun y => weightedSynthesis .fourier h hh f hf y * heatSymbol h t y) =
    (fun y => heatSymbol h t y * weightedSynthesis .fourier h hh f hf y) by funext y; ring]
  exact H

/-- Transfer a real-even Fourier multiplier to the actual joint Hartley l2 transform.
Evenness, not reality, is the required condition for this identity. -/
theorem even_kernel_joint_L2_v49_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f k : Seq d) (hf : SeqMem h 2 f) (hk : SeqMem h 1 k) (he : reflect k = k) :
    hilbertTransform .joint h hh (convF h f k) =ᵐ[freqMeasure d h]
      fun y => fourier h k y * hilbertTransform .joint h hh f y := by
  have hm := fourier_conv_mem_two_candidate h hh f k hf hk
  have H := joint_hilbert_frequency_mix_candidate h hh (convF h f k) hm
  have F := fourier_hilbert_multiplier_candidate h hh f k hf hk
  have R := (physical_neg_preserving_candidate d h).quasiMeasurePreserving.ae F
  have G := joint_hilbert_frequency_mix_candidate h hh f hf
  filter_upwards [H,F,R,G] with y hy hF hR hG
  change hilbertTransform .fourier h hh (convF h f k) (-y) =
    hilbertTransform .fourier h hh f (-y) * fourier h k (-y) at hR
  have E : fourier h k (-y) = fourier h k y := by rw [← fourier_reflect,he]
  rw [hy,hF,hR,E,hG]
  ring

theorem heatSolution_joint_L2_v49_candidate {d : ℕ} (h κ t : ℝ) (hh : 0 < h) (hκ : 0 < κ)
    (ht : 0 ≤ t) (f : Seq d) (hf : SeqMem h 2 f) :
    hilbertTransform .joint h hh (heatSolution h κ f t) =ᵐ[freqMeasure d h]
      fun y => heatSymbol h (κ*t) y * hilbertTransform .joint h hh f y := by
  have H := heatKernel_mem_symbol_v45_candidate (d:=d) h (κ*t) hh (mul_nonneg hκ.le ht)
  unfold heatSolution
  rw [convF_comm_series h (heatKernel h (κ*t)) f]
  have E := even_kernel_joint_L2_v49_candidate h hh f (heatKernel h (κ*t)) hf H.1
    (heatKernel_even_v45_candidate h (κ*t) hh (mul_nonneg hκ.le ht))
  simpa only [H.2] using E

/-- The exact zero-time wave kernels follow by Fourier injectivity. -/
theorem waveKernel_initial_v49_candidate {d : ℕ} (h c : ℝ) (hh : 0 < h) (hc : 0 < c) (hd : 0 < d) :
    waveCosKernel (d:=d) h c 0 = delta h 0 ∧ waveSinKernel (d:=d) h c 0 = 0 := by
  have H := waveKernel_properties_v47_candidate (d:=d) h c 0 hh hc le_rfl hd
  constructor
  · apply fourier_absolute_injective_candidate h hh _ _ H.1.1 (delta_mem_one h hh)
    rw [H.1.2.2,fourier_delta_zero_candidate h hh]
    funext y; simp [waveCosSymbol]
  · apply fourier_absolute_injective_candidate h hh _ _ H.2.1 (by simp [SeqMem])
    rw [H.2.2.2]
    funext y
    by_cases E : omega h y = 0 <;> simp [waveSinSymbol,E,fourier]

theorem waveSolution_initial_v49_candidate {d : ℕ} (h c : ℝ) (hh : 0 < h) (hc : 0 < c) (hd : 0 < d)
    (f g : Seq d) : waveSolution h c f g 0 = f := by
  obtain ⟨C,S⟩ := waveKernel_initial_v49_candidate (d:=d) h c hh hc hd
  unfold waveSolution
  rw [C,S,convF_delta_left h hh]
  funext n; simp [convF]

/-- Conjugating an absolutely summable sequence reverses Fourier frequency. -/
theorem fourier_conjugate_v49_candidate {d : ℕ} (h : ℝ) (f : Seq d) (y : Frequency d) :
    fourier h (fun n => (starRingEnd ℂ) (f n)) y = (starRingEnd ℂ) (fourier h f (-y)) := by
  unfold fourier
  rw [map_mul,map_pow]
  simp only [Complex.conj_ofReal]
  congr 1
  change (∑' n : Lattice d, (starRingEnd ℂ) (f n) * fourierKernel (phase h n y)) =
    star (∑' n : Lattice d, f n * fourierKernel (phase h n (-y)))
  rw [tsum_star]
  apply tsum_congr
  intro n
  change (starRingEnd ℂ) (f n) * fourierKernel (phase h n y) =
    (starRingEnd ℂ) (f n * fourierKernel (phase h n (-y)))
  rw [map_mul,phase_neg_frequency,fourier_kernel_conjugate,neg_neg]

theorem real_even_symbol_kernel_real_v49_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (k : Seq d)
    (hk : SeqMem h 1 k) (he : ∀ y, fourier h k (-y) = fourier h k y)
    (hr : ∀ y, (fourier h k y).im = 0) : ∀ n, (k n).im = 0 := by
  have hc : SeqMem h 1 (fun n => (starRingEnd ℂ) (k n)) := by
    apply summable_seqMem_one h hh
    simpa using seqMem_one_summable h hh k hk
  have E : (fun n => (starRingEnd ℂ) (k n)) = k := by
    apply fourier_absolute_injective_candidate h hh _ _ hc hk
    funext y
    rw [fourier_conjugate_v49_candidate,he]
    apply Complex.ext <;> simp [hr y]
  intro n
  have J := congrArg Complex.im (congrFun E n)
  simp at J
  linarith

theorem waveKernel_real_v49_candidate {d : ℕ} (h c t : ℝ) (hh : 0 < h) (hc : 0 < c)
    (ht : 0 ≤ t) (hd : 0 < d) : (∀ n : Lattice d, (waveCosKernel h c t n).im = 0) ∧
      (∀ n : Lattice d, (waveSinKernel h c t n).im = 0) := by
  have H := waveKernel_properties_v47_candidate (d:=d) h c t hh hc ht hd
  constructor
  · apply real_even_symbol_kernel_real_v49_candidate h hh _ H.1.1
    · intro y; rw [H.1.2.2,wave_cos_symbol_even]
    · intro y
      simp only [H.1.2.2, waveCosSymbol, Complex.ofReal_im]
  · apply real_even_symbol_kernel_real_v49_candidate h hh _ H.2.1
    · intro y; rw [H.2.2.2,wave_sin_symbol_even]
    · intro y
      by_cases E : omega h y = 0
      · simp only [H.2.2.2, waveSinSymbol, if_pos E, Complex.ofReal_im]
      · simp only [H.2.2.2, waveSinSymbol, if_neg E, Complex.ofReal_im]

end Hartley
