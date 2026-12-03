import Hartley.Extensions.InverseExampleV75

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-- The two-sided unit has norm one in each transported norm. -/
theorem transported_units_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) :
    transportedL1 h (delta h (0:Lattice d)) = 1 ∧ transportedSepL1 h (delta h (0:Lattice d)) = 1 := by
  constructor <;> simp [transportedL1,transportedSepL1,phi_delta_zero,tensor_delta_zero_v75_candidate,delta_norm_one_candidate h hh]

/-- The lower and upper norm equivalence constants, stated without division
by a potentially infinite sequence norm. The ratio suprema of Phi and its
inverse below establish sharpness of both constants. -/
theorem transported_norm_equiv_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) :
    seqNorm h 1 f ≤ ENNReal.ofReal (Real.sqrt 2)*transportedL1 h f ∧
    transportedL1 h f ≤ ENNReal.ofReal (Real.sqrt 2)*seqNorm h 1 f := by
  have A := (reflection_upper_all_candidate h hh 1 one_ne_zero f).1
  have B := (reflection_upper_all_candidate h hh 1 one_ne_zero (phi f)).2.1
  rw [phi_inverse] at B
  have E : reflectionBound 1 = ENNReal.ofReal (Real.sqrt 2) := by
    rw [reflectionBound_real_candidate,Real.sqrt_eq_rpow]
    norm_num [Targets.reciprocal]
  rw [E] at A B
  exact ⟨B,A⟩

/-- Explicit coordinate isometry data: both maps are bijective, norm
preserving, and intertwine the original product with Fourier convolution.
The common target carrier is complete and has the complete algebra laws
in Targets.FourierBanachAll. -/
def Targets.HartleyTransportV75 : Prop := ∀ (d : ℕ) (h : ℝ) (hh : 0 < h),
    CompleteSpace (FourierL1Carrier d) ∧
    (∀ (f : Seq d) (hf : SeqMem h 1 f),
      hartleyL1Sequence h (hartleyL1Coefficients h hh f hf) = f ∧
      sepL1SequenceV75 h (sepL1CoefficientsV75 h hh f hf) = f ∧
      ENNReal.ofReal ‖hartleyL1Coefficients h hh f hf‖ = transportedL1 h f ∧
      ENNReal.ofReal ‖sepL1CoefficientsV75 h hh f hf‖ = transportedSepL1 h f) ∧
    (∀ x : FourierL1Carrier d,
      hartleyL1Coefficients h hh (hartleyL1Sequence h x) (hartleyL1Sequence_mem_candidate h hh x) = x ∧
      sepL1CoefficientsV75 h hh (sepL1SequenceV75 h x) (sepL1_mem_v75_candidate h hh x) = x) ∧
    SequenceLinear (@phi d) ∧ SequenceLinear (@tensorPhi d) ∧
    (∀ (f g : Seq d) (hf : SeqMem h 1 f) (hg : SeqMem h 1 g),
      hartleyL1Coefficients h hh (convH h f g) (convH_mem_one h hh f g hf hg) =
        physicalL1Product h hh (hartleyL1Coefficients h hh f hf) (hartleyL1Coefficients h hh g hg) ∧
      sepL1CoefficientsV75 h hh (convSep h f g) (convSep_mem_one h hh f g hf hg) =
        physicalL1Product h hh (sepL1CoefficientsV75 h hh f hf) (sepL1CoefficientsV75 h hh g hg))

theorem hartleyTransport_v75_candidate : Targets.HartleyTransportV75 := by
  intro d h hh
  exact ⟨inferInstance,
    fun f hf => ⟨hartleyL1_left_candidate h hh f hf,sepL1_left_v75_candidate h hh f hf,
      hartleyL1_norm_candidate h hh f hf,sepL1_norm_v75_candidate h hh f hf⟩,
    fun x => ⟨hartleyL1_right_candidate h hh x,sepL1_right_v75_candidate h hh x⟩,
    (reflection_sequence_linear_candidate d).1,(reflection_sequence_linear_candidate d).2.2.1,
    fun f g hf hg => ⟨hartley_product_carrier_v56_candidate h hh f g hf hg,sepL1_product_v75_candidate h hh f g hf hg⟩⟩

/-- The mixed product defects hold in every positive dimension. -/
theorem mixed_defects_v75_candidate (d : ℕ) (hd : 0 < d) (h : ℝ) (hh : 0 < h) :
    ∃ f : Seq d, SeqMem h 1 f ∧
      convHF h f (delta h 0) ≠ convHF h (delta h 0) f ∧
      convHF h (convHF h f (delta h 0)) (delta h 0) ≠ convHF h f (convHF h (delta h 0) (delta h 0)) := by
  obtain ⟨f,hf,hne⟩ := exists_noneven_mem_one d hd h hh
  exact ⟨f,hf,convHF_defects_of_noneven h hh f hf hne⟩

/-- Direct form of the norm equivalence in the manuscript. -/
theorem transported_norm_equiv_direct_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) :
    seqNorm h 1 f / ENNReal.ofReal (Real.sqrt 2) ≤ transportedL1 h f ∧
    transportedL1 h f ≤ ENNReal.ofReal (Real.sqrt 2)*seqNorm h 1 f := by
  have H := transported_norm_equiv_v75_candidate h hh f
  refine ⟨?_,H.2⟩
  apply (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 (by norm_num)))) ENNReal.ofReal_ne_top).mpr
  simpa [mul_comm] using H.1

/-- Pairwise algebra isometry Phi_d^{-1} Phi from joint to separable coordinates. -/
theorem joint_to_sep_isometry_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f g : Seq d) (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) :
    SeqMem h 1 (tensorPhiInv (phi f)) ∧
    transportedSepL1 h (tensorPhiInv (phi f)) = transportedL1 h f ∧
    tensorPhiInv (phi (convH h f g)) = convSep h (tensorPhiInv (phi f)) (tensorPhiInv (phi g)) := by
  refine ⟨tensorInv_mem_one h hh _ (phi_mem_one h hh f hf),?_,?_⟩
  · unfold transportedSepL1 transportedL1; rw [tensor_inverse']
  · unfold convSep
    rw [tensor_inverse',tensor_inverse',phi_convH_actual h hh f g hf hg]

/-- Complete proposition candidate for prop:algebra. The transported spaces
are represented on the actual complete carrier, not on a finite grid.
The separate closed even carrier inherits the original Fourier norm. -/
def Targets.AlgebraAllV75 : Prop := Targets.FourierBanachAll ∧ Targets.SharpPhiNorms ∧
  Targets.HartleyTransportV75 ∧ Targets.Wiener ∧
  (∀ (d : ℕ) (h : ℝ) (hh : 0 < h),
    CompleteSpace (evenCarrierV75 (d:=d) h) ∧
    transportedL1 h (delta h (0:Lattice d)) = 1 ∧ transportedSepL1 h (delta h (0:Lattice d)) = 1 ∧
    (∀ f : Seq d, SeqMem h 1 f →
      (convH h (delta h 0) f = f ∧ convH h f (delta h 0) = f) ∧
      (convSep h (delta h 0) f = f ∧ convSep h f (delta h 0) = f) ∧
      seqNorm h 1 f / ENNReal.ofReal (Real.sqrt 2) ≤ transportedL1 h f ∧
      transportedL1 h f ≤ ENNReal.ofReal (Real.sqrt 2)*seqNorm h 1 f ∧
      convHF h (delta h 0) f = f ∧ convHF h f (delta h 0) = phiInv f ∧
      convHF h (convHF h f (delta h 0)) (delta h 0) = reflect f ∧
      (convHF h f (delta h 0) = f ↔ reflect f = f)) ∧
    (∀ e : Seq d, SeqMem h 1 e → (∀ f, SeqMem h 1 f → convH h e f = f) → e = delta h 0) ∧
    (∀ e : Seq d, SeqMem h 1 e → (∀ f, SeqMem h 1 f → convHF h e f = f) → e = delta h 0) ∧
    (∀ (f g : Seq d), SeqMem h 1 f → SeqMem h 1 g →
      transportedL1 h (convH h f g) ≤ transportedL1 h f*transportedL1 h g ∧
      transportedSepL1 h (convSep h f g) ≤ transportedSepL1 h f*transportedSepL1 h g ∧
      transportedL1 h (convHF h f g) ≤ seqNorm h 1 f*transportedL1 h g ∧
      SeqMem h 1 (tensorPhiInv (phi f)) ∧
      transportedSepL1 h (tensorPhiInv (phi f)) = transportedL1 h f ∧
      tensorPhiInv (phi (convH h f g)) = convSep h (tensorPhiInv (phi f)) (tensorPhiInv (phi g))) ∧
    (∀ f g k : Seq d, SeqMem h 1 f → SeqMem h 1 g → SeqMem h 1 k →
      convHF h (convF h f g) k = convHF h f (convHF h g k)) ∧
    (∀ f g : Seq d, SeqMem h 1 f → SeqMem h 1 g → reflect f = f → reflect g = g →
      SeqMem h 1 (convF h f g) ∧ reflect (convF h f g) = convF h f g ∧
      convH h f g = convF h f g ∧ convHF h f g = convF h f g) ∧
    (∀ E : Set (Seq d), (∀ f ∈ E, SeqMem h 1 f) →
      (∀ f ∈ E, convHF h f (delta h 0) = f) → E ⊆ {f | reflect f = f}) ∧
    (∀ χ : FourierL1Carrier d →L[ℂ] ℂ, IsL1CharacterV75 h hh χ ↔
      ∃ y ∈ box d h, (∀ (f : Seq d) (hf : SeqMem h 1 f),
        χ (hartleyL1Coefficients h hh f hf) = jointHartley h f y ∧
        χ (sepL1CoefficientsV75 h hh f hf) = sepHartley h f y))) ∧
  (∀ (d : ℕ) (h : ℝ), 0 < d → 0 < h →
    (¬ ∃ e : Seq d, SeqMem h 1 e ∧ ∀ g, SeqMem h 1 g → convHF h g e = g) ∧
    (∃ f : Seq d, SeqMem h 1 f ∧ convHF h f (delta h 0) ≠ convHF h (delta h 0) f ∧
      convHF h (convHF h f (delta h 0)) (delta h 0) ≠ convHF h f (convHF h (delta h 0) (delta h 0)))) ∧
  (∀ (d : ℕ) (h : ℝ), 0 < h → ∀ (t : ℝ) (j : Fin d),
    ((∃ g : Seq d, SeqMem h 1 g ∧ convH h (hartleyExampleV75 h t j) g = delta h 0 ∧
      convH h g (hartleyExampleV75 h t j) = delta h 0) ↔ |t| < 1/Real.sqrt 2) ∧
    (∀ g : Seq d, SeqMem h 1 g → |t| < 1/Real.sqrt 2 →
      convH h (hartleyExampleV75 h t j) g = delta h 0 →
      transportedL1 h g = ENNReal.ofReal (1/(1-Real.sqrt 2*|t|))))

theorem algebraAll_v75_candidate : Targets.AlgebraAllV75 := by
  refine ⟨fourierBanachAll_v48_candidate,sharpPhiNorms_all_candidate,hartleyTransport_v75_candidate,wiener_v72_candidate,?_,?_,?_⟩
  · intro d h hh
    refine ⟨evenCarrier_complete_v75_candidate h hh,(transported_units_v75_candidate h hh).1,(transported_units_v75_candidate h hh).2,
      ?_,hartley_unit_unique_v56_candidate h hh,mixed_left_unit_unique_v56_candidate h hh,?_,
      convHF_module_actual h hh,even_algebra_product_v56_candidate h hh,even_algebra_maximal_v56_candidate h hh,
      character_transport_v75_candidate h hh⟩
    · intro f hf
      exact ⟨convH_unit_actual h hh f hf,sep_unit_v75_candidate h hh f,
        (transported_norm_equiv_direct_v75_candidate h hh f).1,(transported_norm_equiv_direct_v75_candidate h hh f).2,
        convHF_left_unit_actual h hh f hf,convHF_right_delta_actual h hh f hf,
        convHF_double_delta_actual h hh f hf,mixed_right_unit_even_v56_candidate h hh f hf⟩
    · intro f g hf hg
      exact ⟨transported_H_submul_candidate h hh f g hf hg,transported_sep_submul_candidate h hh f g hf hg,
        transported_HF_module_bound_candidate h hh f g hf hg,joint_to_sep_isometry_v75_candidate h hh f g hf hg⟩
  · intro d h hd hh
    exact ⟨convHF_no_right_unit d hd h hh,mixed_defects_v75_candidate d hd h hh⟩
  · intro d h hh t j
    have H : Real.sqrt 2*|t| < 1 ↔ |t| < 1/Real.sqrt 2 := by
      rw [lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]; rw [mul_comm]
    exact ⟨(hartleyExample_invertible_v75_candidate h hh t j).trans H,
      fun g hg ht he => hartleyExample_inverse_norm_v75_candidate h hh t j g hg (H.mpr ht) he⟩

end Hartley
