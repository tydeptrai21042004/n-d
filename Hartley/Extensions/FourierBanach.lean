import Hartley.Extensions.BracewellHilbert
import Hartley.Extensions.FourierBasicComplete

open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Hartley

/-- Complete coefficient carrier, with its existing Mathlib Banach-space
norm. Physical sequences are represented by h^d f(n), not by f(n). -/
abbrev FourierL1Carrier (d : ℕ) := lp (fun _ : Lattice d => ℂ) 1

noncomputable def physicalL1Coefficients {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 1 f) : FourierL1Carrier d :=
  ⟨fun n => (h:ℂ)^d*f n, by
    apply memℓp_gen
    have H := (seqMem_one_summable h hh f hf).mul_left (h^d)
    simpa [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh] using H⟩

noncomputable def physicalL1Sequence {d : ℕ} (h : ℝ) (x : FourierL1Carrier d) : Seq d :=
  fun n => ((h:ℂ)^d)⁻¹*x n

theorem physicalL1Sequence_mem_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (x : FourierL1Carrier d) : SeqMem h 1 (physicalL1Sequence h x) := by
  apply summable_seqMem_one h hh
  have H : Summable (fun n => ‖x n‖) := by
    have hp : 0 < (1 : ℝ≥0∞).toReal := by norm_num
    have hx : Memℓp (fun n : Lattice d => x n) (1 : ℝ≥0∞) := lp.memℓp x
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      (Memℓp.summable hp hx)
  simpa only [physicalL1Sequence,norm_mul] using H.mul_left ‖((h:ℂ)^d)⁻¹‖

theorem physicalL1_left_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) : physicalL1Sequence h (physicalL1Coefficients h hh f hf) = f := by
  funext n
  have H : (h:ℂ)^d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hh.ne')
  change ((h:ℂ)^d)⁻¹*((h:ℂ)^d*f n) = f n
  rw [← mul_assoc,inv_mul_cancel₀ H,one_mul]

theorem physicalL1_right_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (x : FourierL1Carrier d) :
    physicalL1Coefficients h hh (physicalL1Sequence h x) (physicalL1Sequence_mem_candidate h hh x) = x := by
  ext n
  have H : (h:ℂ)^d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hh.ne')
  change (h:ℂ)^d*(((h:ℂ)^d)⁻¹*x n) = x n
  rw [← mul_assoc,mul_inv_cancel₀ H,one_mul]

theorem physicalL1_norm_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) : ENNReal.ofReal ‖physicalL1Coefficients h hh f hf‖ = seqNorm h 1 f := by
  let x := physicalL1Coefficients h hh f hf
  have H := lp.norm_rpow_eq_tsum (p := (1 : ℝ≥0∞)) (by norm_num) x
  have E : ‖x‖ = h^d * ∑' n, ‖f n‖ := by
    simpa [x,physicalL1Coefficients,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,tsum_mul_left] using H
  rw [seqNorm_one_real_sum h hh f (seqMem_one_summable h hh f hf)]
  exact congrArg ENNReal.ofReal E

/-- Concrete multiplication and unit on the complete carrier. -/
noncomputable def physicalL1Product {d : ℕ} (h : ℝ) (hh : 0 < h)
    (x y : FourierL1Carrier d) : FourierL1Carrier d :=
  physicalL1Coefficients h hh (convF h (physicalL1Sequence h x) (physicalL1Sequence h y))
    (convF_mem_one h hh _ _ (physicalL1Sequence_mem_candidate h hh x) (physicalL1Sequence_mem_candidate h hh y))

noncomputable def physicalL1Unit {d : ℕ} (h : ℝ) (hh : 0 < h) : FourierL1Carrier d :=
  physicalL1Coefficients h hh (delta h 0) (delta_mem_one h hh)

theorem physicalL1Product_sequence_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (x y : FourierL1Carrier d) :
    physicalL1Sequence h (physicalL1Product h hh x y) = convF h (physicalL1Sequence h x) (physicalL1Sequence h y) :=
  physicalL1_left_candidate h hh _ _

theorem physicalL1Sequence_injective_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) :
    Function.Injective (physicalL1Sequence (d:=d) h) := by
  intro x y H
  calc
    x = physicalL1Coefficients h hh (physicalL1Sequence h x) (physicalL1Sequence_mem_candidate h hh x) := (physicalL1_right_candidate h hh x).symm
    _ = physicalL1Coefficients h hh (physicalL1Sequence h y) (physicalL1Sequence_mem_candidate h hh y) := by congr 1
    _ = y := physicalL1_right_candidate h hh y

theorem physicalL1Sequence_norm_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (x : FourierL1Carrier d) :
    seqNorm h 1 (physicalL1Sequence h x) = ENNReal.ofReal ‖x‖ := by
  rw [← physicalL1_norm_candidate h hh _ (physicalL1Sequence_mem_candidate h hh x),physicalL1_right_candidate]

theorem physicalL1Product_norm_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (x y : FourierL1Carrier d) :
    ‖physicalL1Product h hh x y‖ ≤ ‖x‖*‖y‖ := by
  have H := fourier_young_bound h hh 1 1 1 (by norm_num [Targets.YoungAdmissible])
    (physicalL1Sequence h x) (physicalL1Sequence h y) (physicalL1Sequence_mem_candidate h hh x) (physicalL1Sequence_mem_candidate h hh y)
  rw [← physicalL1Product_sequence_candidate h hh x y,physicalL1Sequence_norm_candidate h hh,
    physicalL1Sequence_norm_candidate h hh,physicalL1Sequence_norm_candidate h hh,
    ← ENNReal.ofReal_mul (norm_nonneg _)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp H

theorem physicalL1Product_assoc_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (x y z : FourierL1Carrier d) :
    physicalL1Product h hh (physicalL1Product h hh x y) z = physicalL1Product h hh x (physicalL1Product h hh y z) := by
  apply physicalL1Sequence_injective_candidate h hh
  simp only [physicalL1Product_sequence_candidate]
  exact convF_assoc_series h hh _ _ _ (physicalL1Sequence_mem_candidate h hh x) (physicalL1Sequence_mem_candidate h hh y) (physicalL1Sequence_mem_candidate h hh z)

theorem physicalL1Product_comm_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (x y : FourierL1Carrier d) :
    physicalL1Product h hh x y = physicalL1Product h hh y x := by
  apply physicalL1Sequence_injective_candidate h hh
  simp only [physicalL1Product_sequence_candidate]
  exact convF_comm_series h _ _

theorem physicalL1Unit_laws_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (x : FourierL1Carrier d) :
    physicalL1Product h hh (physicalL1Unit h hh) x = x ∧ physicalL1Product h hh x (physicalL1Unit h hh) = x := by
  constructor <;> apply physicalL1Sequence_injective_candidate h hh <;>
    simp only [physicalL1Product_sequence_candidate,physicalL1Unit,physicalL1_left_candidate]
  · exact convF_delta_left h hh _
  · exact convF_delta_right h hh _

/-- Fourier linearity on its genuine l¹ domain. -/
theorem fourier_add_absolute_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) : fourier h (f+g) = fourier h f+fourier h g := by
  funext y
  unfold fourier
  simp only [Pi.add_apply,add_mul]
  rw [((fourier_absolute h f (seqMem_one_summable h hh f hf) y).of_norm).tsum_add
    ((fourier_absolute h g (seqMem_one_summable h hh g hg) y).of_norm),mul_add]

theorem fourier_smul_absolute_candidate {d : ℕ} (h : ℝ) (c : ℂ) (f : Seq d) :
    fourier h (c • f) = c • fourier h f := by
  funext y
  unfold fourier
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,tsum_mul_left]
  ring

theorem convF_add_left_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f g k : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) (hk : SeqMem h 1 k) :
    convF h (f+g) k = convF h f k+convF h g k := by
  apply fourier_absolute_injective_candidate h hh
  · exact convF_mem_one h hh _ _ (hf.add hg) hk
  · exact (convF_mem_one h hh _ _ hf hk).add (convF_mem_one h hh _ _ hg hk)
  · funext y
    rw [fourier_convolution_factorization h hh _ _ (hf.add hg) hk,
      fourier_add_absolute_candidate h hh f g hf hg,
      fourier_add_absolute_candidate h hh _ _ (convF_mem_one h hh _ _ hf hk) (convF_mem_one h hh _ _ hg hk)]
    simp only [Pi.add_apply]
    rw [fourier_convolution_factorization h hh _ _ hf hk,fourier_convolution_factorization h hh _ _ hg hk]
    ring

theorem convF_smul_left_candidate {d : ℕ} (h : ℝ) (c : ℂ) (f g : Seq d) :
    convF h (c • f) g = c • convF h f g := by
  funext n
  unfold convF
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,tsum_mul_left]
  ring

/-- A continuous function on the actual compact frequency box. -/
noncomputable def physicalFourierContinuous {d : ℕ} (h : ℝ) (hh : 0 < h) (x : FourierL1Carrier d) : ContinuousMap (box d h) ℂ :=
  ⟨fun y => fourier h (physicalL1Sequence h x) y.val,
    (fourier_continuous h hh _ (seqMem_one_summable h hh _ (physicalL1Sequence_mem_candidate h hh x))).comp continuous_subtype_val⟩

theorem physicalFourierContinuous_mul_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (x y : FourierL1Carrier d) :
    physicalFourierContinuous h hh (physicalL1Product h hh x y) = physicalFourierContinuous h hh x * physicalFourierContinuous h hh y := by
  ext z
  change fourier h (physicalL1Sequence h (physicalL1Product h hh x y)) z.val = _
  rw [physicalL1Product_sequence_candidate]
  exact fourier_convolution_factorization h hh _ _ (physicalL1Sequence_mem_candidate h hh x) (physicalL1Sequence_mem_candidate h hh y) z.val

/-- Completeness of the normalized coefficient carrier, with the explicit
physical sequence correspondence. A normed-ring instance is separate. -/
def Targets.FourierBanachCarrier : Prop := ∀ (d : ℕ) (h : ℝ) (hh : 0 < h),
    CompleteSpace (FourierL1Carrier d) ∧
    (∀ f : Seq d, ∀ hf : SeqMem h 1 f,
      physicalL1Sequence h (physicalL1Coefficients h hh f hf)=f ∧
      ENNReal.ofReal ‖physicalL1Coefficients h hh f hf‖=seqNorm h 1 f) ∧
    (∀ x : FourierL1Carrier d, physicalL1Coefficients h hh (physicalL1Sequence h x)
      (physicalL1Sequence_mem_candidate h hh x)=x) ∧
    (∀ x y : FourierL1Carrier d, ‖physicalL1Product h hh x y‖≤‖x‖*‖y‖ ∧
      physicalL1Product h hh x y=physicalL1Product h hh y x) ∧
    (∀ x y z : FourierL1Carrier d, physicalL1Product h hh (physicalL1Product h hh x y) z=
      physicalL1Product h hh x (physicalL1Product h hh y z)) ∧
    (∀ x : FourierL1Carrier d, physicalL1Product h hh (physicalL1Unit h hh) x=x ∧
      physicalL1Product h hh x (physicalL1Unit h hh)=x) ∧
    (∀ x y : FourierL1Carrier d, physicalFourierContinuous h hh (physicalL1Product h hh x y)=
      physicalFourierContinuous h hh x * physicalFourierContinuous h hh y)

theorem fourierBanachCarrier_candidate : Targets.FourierBanachCarrier := by
  intro d h hh
  exact ⟨inferInstance,fun f hf => ⟨physicalL1_left_candidate h hh f hf,physicalL1_norm_candidate h hh f hf⟩,
    physicalL1_right_candidate h hh,fun x y => ⟨physicalL1Product_norm_candidate h hh x y,physicalL1Product_comm_candidate h hh x y⟩,
    physicalL1Product_assoc_candidate h hh,physicalL1Unit_laws_candidate h hh,physicalFourierContinuous_mul_candidate h hh⟩

example : Targets.FourierBanachCarrier := fourierBanachCarrier_candidate
end Hartley
