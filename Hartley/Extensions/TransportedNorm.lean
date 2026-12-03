import Hartley.Extensions.FourierBanach
import Hartley.ReflectionYoung
import Hartley.SpectralReduction

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

noncomputable def transportedL1 {d : ℕ} (h : ℝ) (f : Seq d) : ℝ≥0∞ := seqNorm h 1 (phi f)
noncomputable def transportedSepL1 {d : ℕ} (h : ℝ) (f : Seq d) : ℝ≥0∞ := seqNorm h 1 (tensorPhi f)

/-- The actual transported norms are submultiplicative on the full l1 domain. -/
theorem transported_H_submul_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) :
    transportedL1 h (convH h f g) ≤ transportedL1 h f * transportedL1 h g := by
  unfold transportedL1
  rw [phi_convH_actual h hh f g hf hg]
  exact fourier_young_bound h hh 1 1 1 (by simp [Targets.YoungAdmissible]) _ _
    (phi_mem_one h hh f hf) (phi_mem_one h hh g hg)

theorem transported_HF_module_bound_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) :
    transportedL1 h (convHF h f g) ≤ seqNorm h 1 f * transportedL1 h g := by
  unfold transportedL1
  rw [phi_convHF_actual h hh f g hf hg]
  exact fourier_young_bound h hh 1 1 1 (by simp [Targets.YoungAdmissible]) _ _ hf (phi_mem_one h hh g hg)

theorem transported_sep_submul_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) :
    transportedSepL1 h (convSep h f g) ≤ transportedSepL1 h f * transportedSepL1 h g := by
  unfold transportedSepL1 convSep
  rw [tensor_inverse']
  exact fourier_young_bound h hh 1 1 1 (by simp [Targets.YoungAdmissible]) _ _
    (tensor_mem_one h hh f hf) (tensor_mem_one h hh g hg)

/-- Concrete complete carrier for the transported Hartley norm. -/
noncomputable def hartleyL1Coefficients {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) : FourierL1Carrier d :=
  physicalL1Coefficients h hh (phi f) (phi_mem_one h hh f hf)

noncomputable def hartleyL1Sequence {d : ℕ} (h : ℝ) (x : FourierL1Carrier d) : Seq d :=
  phiInv (physicalL1Sequence h x)

theorem hartleyL1Sequence_mem_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (x : FourierL1Carrier d) :
    SeqMem h 1 (hartleyL1Sequence h x) :=
  phiInv_mem_one h hh _ (physicalL1Sequence_mem_candidate h hh x)

theorem hartleyL1_left_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) (hf : SeqMem h 1 f) :
    hartleyL1Sequence h (hartleyL1Coefficients h hh f hf) = f := by
  unfold hartleyL1Sequence hartleyL1Coefficients
  rw [physicalL1_left_candidate,phi_inverse]

theorem hartleyL1_right_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (x : FourierL1Carrier d) :
    hartleyL1Coefficients h hh (hartleyL1Sequence h x) (hartleyL1Sequence_mem_candidate h hh x) = x := by
  unfold hartleyL1Coefficients hartleyL1Sequence
  simp only [phi_inverse',physicalL1_right_candidate]

theorem hartleyL1_norm_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) (hf : SeqMem h 1 f) :
    ENNReal.ofReal ‖hartleyL1Coefficients h hh f hf‖ = transportedL1 h f :=
  physicalL1_norm_candidate h hh _ _

/-- Exact inverse transform formula, conditional only on an existing inverse.
This does not assert Wiener sufficiency. -/
theorem hartley_inverse_formula_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) (H : convH h f g = delta h 0) :
    g = inverseHartley h (fun y => (jointHartley h f y)⁻¹) := by
  have E : jointHartley h g = fun y => (jointHartley h f y)⁻¹ := by
    funext y
    have K := joint_convolution_factorization h hh f g hf hg y
    rw [H,joint_delta_zero_transform h hh] at K
    have nz := wiener_necessary_candidate h hh f g hf hg H y
    apply (mul_left_cancel₀ nz)
    rw [← K,mul_inv_cancel₀ nz]
  rw [← E,inverseHartley_absolute_candidate h hh g hg]

end Hartley
