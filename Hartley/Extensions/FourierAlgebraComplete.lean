import Hartley.Extensions.HeatKernelSeries
import Hartley.Extensions.SpectralMultiplier

open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Hartley

/-! V48: the complete normalized coefficient carrier with explicit algebra
operations. No extra multiplication typeclass on the existing lp space is
installed: its ordinary pointwise operations must not be confused with convolution. -/

theorem physicalL1_add_v48_candidate {d : ℕ} (h : ℝ) (x y : FourierL1Carrier d) :
    physicalL1Sequence h (x+y) = physicalL1Sequence h x + physicalL1Sequence h y := by
  funext n
  simp [physicalL1Sequence,mul_add]

theorem physicalL1_smul_v48_candidate {d : ℕ} (h : ℝ) (c : ℂ) (x : FourierL1Carrier d) :
    physicalL1Sequence h (c • x) = c • physicalL1Sequence h x := by
  funext n
  simp [physicalL1Sequence,smul_eq_mul]
  ring

theorem physicalL1Product_add_v48_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (x y z : FourierL1Carrier d) :
    physicalL1Product h hh (x+y) z = physicalL1Product h hh x z + physicalL1Product h hh y z := by
  apply physicalL1Sequence_injective_candidate h hh
  simp only [physicalL1_add_v48_candidate,physicalL1Product_sequence_candidate]
  exact convF_add_left_candidate h hh _ _ _ (physicalL1Sequence_mem_candidate h hh x)
    (physicalL1Sequence_mem_candidate h hh y) (physicalL1Sequence_mem_candidate h hh z)

theorem physicalL1Product_smul_v48_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (c : ℂ) (x y : FourierL1Carrier d) :
    physicalL1Product h hh (c • x) y = c • physicalL1Product h hh x y := by
  apply physicalL1Sequence_injective_candidate h hh
  simp only [physicalL1_smul_v48_candidate,physicalL1Product_sequence_candidate]
  exact convF_smul_left_candidate h c _ _

theorem physicalL1Product_add_right_v48_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (x y z : FourierL1Carrier d) :
    physicalL1Product h hh x (y+z) = physicalL1Product h hh x y + physicalL1Product h hh x z := by
  rw [physicalL1Product_comm_candidate h hh x (y+z),physicalL1Product_add_v48_candidate,
    physicalL1Product_comm_candidate h hh y x,physicalL1Product_comm_candidate h hh z x]

theorem physicalL1Product_smul_right_v48_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (c : ℂ) (x y : FourierL1Carrier d) :
    physicalL1Product h hh x (c • y) = c • physicalL1Product h hh x y := by
  rw [physicalL1Product_comm_candidate h hh x (c • y),physicalL1Product_smul_v48_candidate,
    physicalL1Product_comm_candidate h hh y x]

theorem physicalL1Unit_norm_v48_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) :
    ‖physicalL1Unit (d:=d) h hh‖ = 1 := by
  have H := physicalL1_norm_candidate h hh (delta h (0 : Lattice d)) (delta_mem_one h hh)
  rw [delta_norm_one_candidate h hh] at H
  have E := congrArg ENNReal.toReal H
  simpa [physicalL1Unit,ENNReal.toReal_ofReal (norm_nonneg _)] using E

theorem physicalFourier_unit_v48_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) :
    physicalFourierContinuous (d:=d) h hh (physicalL1Unit h hh) = 1 := by
  ext y
  change fourier h (physicalL1Sequence h (physicalL1Unit h hh)) y.val = 1
  rw [physicalL1Unit,physicalL1_left_candidate,fourier_delta_zero_candidate h hh]

theorem physicalFourier_add_v48_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (x y : FourierL1Carrier d) :
    physicalFourierContinuous h hh (x+y) = physicalFourierContinuous h hh x + physicalFourierContinuous h hh y := by
  ext z
  change fourier h (physicalL1Sequence h (x+y)) z.val = _
  rw [physicalL1_add_v48_candidate,fourier_add_absolute_candidate h hh _ _
    (physicalL1Sequence_mem_candidate h hh x) (physicalL1Sequence_mem_candidate h hh y)] <;> rfl

theorem physicalFourier_smul_v48_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (c : ℂ) (x : FourierL1Carrier d) :
    physicalFourierContinuous h hh (c • x) = c • physicalFourierContinuous h hh x := by
  ext z
  change fourier h (physicalL1Sequence h (c • x)) z.val = _
  rw [physicalL1_smul_v48_candidate,fourier_smul_v36_candidate] <;> rfl

theorem physicalFourier_injective_v48_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) :
    Function.Injective (physicalFourierContinuous (d:=d) h hh) := by
  intro x y E
  apply physicalL1Sequence_injective_candidate h hh
  rw [← inverseFourier_absolute_candidate h hh _ (physicalL1Sequence_mem_candidate h hh x),
    ← inverseFourier_absolute_candidate h hh _ (physicalL1Sequence_mem_candidate h hh y)]
  funext n
  unfold inverseFourier
  apply integral_congr_ae
  filter_upwards [physical_ae_box_v41_candidate d h] with z hz
  have J := congrArg (fun u : ContinuousMap (box d h) ℂ => u ⟨z,hz⟩) E
  change fourier h (physicalL1Sequence h x) z = fourier h (physicalL1Sequence h y) z at J
  rw [J]

theorem physicalFourier_bound_v48_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (x : FourierL1Carrier d) (y : box d h) :
    ‖physicalFourierContinuous h hh x y‖ ≤ ‖x‖ := by
  have H := fourier_l1_bound h hh _ (seqMem_one_summable h hh _ (physicalL1Sequence_mem_candidate h hh x)) y.val
  have E := physicalL1Sequence_norm_candidate h hh x
  rw [seqNorm_one_real_sum h hh _ (seqMem_one_summable h hh _ (physicalL1Sequence_mem_candidate h hh x))] at E
  have J := congrArg ENNReal.toReal E
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (norm_nonneg _)] at J
  exact H.trans_eq J

/-- Full algebra laws on the complete carrier, pointwise contractivity on the
compact box (equivalent to sup-norm contractivity), positivity and inversion.
The operations are explicit instead of globally changing the lp instance. -/
def Targets.FourierBanachAll : Prop := Targets.FourierBanachCarrier ∧
  ∀ (d : ℕ) (h : ℝ) (hh : 0 < h),
    ‖physicalL1Unit (d:=d) h hh‖ = 1 ∧
    (∀ x y z : FourierL1Carrier d, physicalL1Product h hh (x+y) z = physicalL1Product h hh x z + physicalL1Product h hh y z ∧
      physicalL1Product h hh x (y+z) = physicalL1Product h hh x y + physicalL1Product h hh x z) ∧
    (∀ (c : ℂ) (x y : FourierL1Carrier d), physicalL1Product h hh (c • x) y = c • physicalL1Product h hh x y ∧
      physicalL1Product h hh x (c • y) = c • physicalL1Product h hh x y) ∧
    physicalFourierContinuous (d:=d) h hh (physicalL1Unit h hh) = 1 ∧
    (∀ x y : FourierL1Carrier d, physicalFourierContinuous h hh (x+y) = physicalFourierContinuous h hh x + physicalFourierContinuous h hh y) ∧
    (∀ (c : ℂ) (x : FourierL1Carrier d), physicalFourierContinuous h hh (c • x) = c • physicalFourierContinuous h hh x) ∧
    Function.Injective (physicalFourierContinuous (d:=d) h hh) ∧
    (∀ (x : FourierL1Carrier d) (y : box d h), ‖physicalFourierContinuous h hh x y‖ ≤ ‖x‖) ∧
    (∀ f g : Seq d, SeqMem h 1 f → SeqMem h 1 g → RealNonnegativeSeq f → RealNonnegativeSeq g →
      seqNorm h 1 (convF h f g) = seqNorm h 1 f * seqNorm h 1 g) ∧
    (∀ f : Seq d, SeqMem h 1 f → inverseFourier h (fourier h f) = f)

theorem fourierBanachAll_v48_candidate : Targets.FourierBanachAll := by
  refine ⟨fourierBanachCarrier_candidate,?_⟩
  intro d h hh
  exact ⟨physicalL1Unit_norm_v48_candidate h hh,
    fun x y z => ⟨physicalL1Product_add_v48_candidate h hh x y z,physicalL1Product_add_right_v48_candidate h hh x y z⟩,
    fun c x y => ⟨physicalL1Product_smul_v48_candidate h hh c x y,physicalL1Product_smul_right_v48_candidate h hh c x y⟩,
    physicalFourier_unit_v48_candidate h hh,physicalFourier_add_v48_candidate h hh,physicalFourier_smul_v48_candidate h hh,
    physicalFourier_injective_v48_candidate h hh,physicalFourier_bound_v48_candidate h hh,
    convF_positive_norm_candidate h hh,inverseFourier_absolute_candidate h hh⟩

end Hartley
