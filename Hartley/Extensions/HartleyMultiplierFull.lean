import Hartley.Extensions.LaplacianHilbert
import Hartley.Extensions.SpectralMultiplier

open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Hartley

/-- The joint transform of any square summable sequence is the Fourier
transform of its reflected mixture, as actual representatives. -/
theorem jointHilbert_phi_v52_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 2 f) :
    hilbertTransform .joint h hh f = hilbertTransform .fourier h hh (phi f) := by
  rw [hilbertTransform_of_mem _ _ _ _ hf,
    hilbertTransform_of_mem _ _ _ _ (reflection_mem_two h hh f hf).1,
    joint_hilbert_operator_candidate h hh f hf]

/-- Full l1 × l2 Hartley convolution multiplier. In particular this is not
just a finite-support identity or an identity on l1 ∩ l2. -/
theorem joint_convolution_L2_v52_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (K f : Seq d) (hK : SeqMem h 1 K) (hf : SeqMem h 2 f) :
    SeqMem h 2 (convH h K f) ∧
    hilbertTransform .joint h hh (convH h K f) =ᵐ[freqMeasure d h]
      fun y => jointHartley h K y * hilbertTransform .joint h hh f y := by
  have ha : Targets.YoungAdmissible 1 2 2 := by norm_num [Targets.YoungAdmissible]
  have hφK := phi_mem_one h hh K hK
  have hφf := (reflection_mem_two h hh f hf).1
  let w := convF h (phi f) (phi K)
  have hw : SeqMem h 2 w := fourier_conv_mem_two_candidate h hh _ _ hφf hφK
  have E : convH h K f = phiInv w := by
    rw [joint_transport_full h hh 1 2 2 ha K f hK hf]
    unfold convHTransport w
    rw [convF_comm_series]
  have hm : SeqMem h 2 (convH h K f) := by
    rw [E]; exact (reflection_mem_two h hh w hw).2.1
  have phiE : phi (convH h K f) = w := by rw [E,phi_inverse']
  refine ⟨hm,?_⟩
  rw [jointHilbert_phi_v52_candidate h hh _ hm,phiE,
    jointHilbert_phi_v52_candidate h hh f hf,joint_operator_weighted_l1 h hh K hK]
  have P := fourier_hilbert_multiplier_candidate h hh (phi f) (phi K) hφf hφK
  filter_upwards [P] with y hy
  exact hy.trans (mul_comm _ _)

/-- Mixed convolution with a square summable first input and an absolutely
summable second input, including the actual output Hartley representative. -/
theorem mixed_convolution_L2_v52_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f K : Seq d) (hf : SeqMem h 2 f) (hK : SeqMem h 1 K) :
    SeqMem h 2 (convHF h f K) ∧
    hilbertTransform .joint h hh (convHF h f K) =ᵐ[freqMeasure d h]
      fun y => jointHartley h K y * hilbertTransform .fourier h hh f y := by
  have ha : Targets.YoungAdmissible 2 1 2 := by norm_num [Targets.YoungAdmissible] <;> exact add_comm _ _
  have hφK := phi_mem_one h hh K hK
  let w := convF h f (phi K)
  have hw : SeqMem h 2 w := fourier_conv_mem_two_candidate h hh _ _ hf hφK
  have E : convHF h f K = phiInv w := mixed_transport_full h hh 2 1 2 ha f K hf hK
  have hm : SeqMem h 2 (convHF h f K) := by rw [E]; exact (reflection_mem_two h hh w hw).2.1
  have phiE : phi (convHF h f K) = w := by rw [E,phi_inverse']
  refine ⟨hm,?_⟩
  rw [jointHilbert_phi_v52_candidate h hh _ hm,phiE,joint_operator_weighted_l1 h hh K hK]
  have P := fourier_hilbert_multiplier_candidate h hh f (phi K) hf hφK
  filter_upwards [P] with y hy
  exact hy.trans (mul_comm _ _)

/-- Exact full-domain norm representation, a step toward the spectrum theorem. -/
theorem joint_convolution_L2_norm_v52_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (K f : Seq d) (hK : SeqMem h 1 K) (hf : SeqMem h 2 f) :
    seqNorm h 2 (convH h K f) =
      freqNorm h 2 (fun y => jointHartley h K y * hilbertTransform .joint h hh f y) := by
  obtain ⟨hm,E⟩ := joint_convolution_L2_v52_candidate h hh K f hK hf
  calc
    _ = freqNorm h 2 (hilbertTransform .joint h hh (convH h K f)) := by
      rw [hilbertTransform_of_mem _ _ _ _ hm,weightedSynthesis_norm_candidate]
    _ = _ := eLpNorm_congr_ae E

/-- Operator upper bound by the symbol supremum on the actual frequency box. -/
theorem joint_convolution_L2_bound_v52_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (K f : Seq d) (hK : SeqMem h 1 K) (hf : SeqMem h 2 f)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ y ∈ box d h, ‖jointHartley h K y‖ ≤ M) :
    seqNorm h 2 (convH h K f) ≤ ENNReal.ofReal M * seqNorm h 2 f := by
  rw [joint_convolution_L2_norm_v52_candidate h hh K f hK hf]
  have H := physical_multiplier_bound_v41_candidate h (jointHartley h K)
    (hilbertTransform .joint h hh f) M hM hb
  rw [hilbertTransform_of_mem _ _ _ _ hf,weightedSynthesis_norm_candidate] at H
  rw [hilbertTransform_of_mem _ _ _ _ hf]
  exact H

/-- Each normalized point mass is a norm-preserving left mixed convolution
operator on the whole l2 space, not merely on finite supports. This is the
sufficient point-mass equality direction of Proposition sharp (v). -/
theorem mixed_delta_left_L2_v52_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (m : Lattice d) (g : Seq d) (hg : SeqMem h 2 g) :
    SeqMem h 2 (convHF h (delta h m) g) ∧
      seqNorm h 2 (convHF h (delta h m) g) = seqNorm h 2 g := by
  have ha : Targets.YoungAdmissible 1 2 2 := by norm_num [Targets.YoungAdmissible]
  have hm := delta_shift_mem_candidate h hh m
  have hφg := (reflection_mem_two h hh g hg).1
  let w := convF h (phi g) (delta h m)
  have hw : SeqMem h 2 w := fourier_conv_mem_two_candidate h hh _ _ hφg hm
  have E : convHF h (delta h m) g = phiInv w := by
    rw [mixed_transport_full h hh 1 2 2 ha _ g hm hg]
    unfold convHFTransport w
    rw [convF_comm_series]
  refine ⟨?_,?_⟩
  · rw [E]; exact (reflection_mem_two h hh w hw).2.1
  · rw [E,phiInv_seqNorm_two h hh]
    unfold w
    rw [convF_comm_series h (phi g) (delta h m),convF_delta_shift_candidate h hh m]
    simp only [sub_eq_add_neg]
    rw [lattice_shift_norm_candidate h hh 2 (by norm_num),phi_seqNorm_two h hh]

end Hartley
