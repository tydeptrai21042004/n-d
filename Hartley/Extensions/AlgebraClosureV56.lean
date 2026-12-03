import Hartley.Extensions.FourierAlgebraComplete
import Hartley.Extensions.TransportedNorm

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-! Transport of the actual Hartley products and the maximal even algebra.
The character and Wiener sufficiency obligations remain distinct. -/

theorem hartley_product_carrier_v56_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f g : Seq d) (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) :
    hartleyL1Coefficients h hh (convH h f g) (convH_mem_one h hh f g hf hg) =
    physicalL1Product h hh (hartleyL1Coefficients h hh f hf) (hartleyL1Coefficients h hh g hg) := by
  apply physicalL1Sequence_injective_candidate h hh
  simp only [hartleyL1Coefficients, physicalL1Product_sequence_candidate, physicalL1_left_candidate]
  exact phi_convH_actual h hh f g hf hg

theorem hartley_module_carrier_v56_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f g : Seq d) (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) :
    hartleyL1Coefficients h hh (convHF h f g) (convHF_mem_one h hh f g hf hg) =
    physicalL1Product h hh (physicalL1Coefficients h hh f hf) (hartleyL1Coefficients h hh g hg) := by
  apply physicalL1Sequence_injective_candidate h hh
  simp only [hartleyL1Coefficients, physicalL1Product_sequence_candidate, physicalL1_left_candidate]
  exact phi_convHF_actual h hh f g hf hg

theorem hartley_unit_unique_v56_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (e : Seq d) (he : SeqMem h 1 e)
    (H : ∀ f : Seq d, SeqMem h 1 f → convH h e f = f) : e = delta h 0 := by
  have E := H (delta h 0) (delta_mem_one h hh)
  rw [(convH_unit_actual h hh e he).2] at E
  exact E

theorem mixed_left_unit_unique_v56_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (e : Seq d) (he : SeqMem h 1 e)
    (H : ∀ f : Seq d, SeqMem h 1 f → convHF h e f = f) : e = delta h 0 := by
  have E := H (delta h 0) (delta_mem_one h hh)
  rw [convHF_right_delta_actual h hh e he] at E
  have J := congrArg phi E
  rwa [phi_inverse', phi_delta_zero] at J

theorem even_algebra_product_v56_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f g : Seq d) (hf : SeqMem h 1 f) (hg : SeqMem h 1 g)
    (ef : reflect f = f) (eg : reflect g = g) :
    SeqMem h 1 (convF h f g) ∧ reflect (convF h f g) = convF h f g ∧
    convH h f g = convF h f g ∧ convHF h f g = convF h f g := by
  refine ⟨convF_mem_one h hh f g hf hg, ?_, ?_⟩
  · rw [convF_reflect_both, ef, eg]
  · exact even_kernel_weighted h hh 1 one_ne_zero f g hf hg ef

theorem mixed_right_unit_even_v56_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 1 f) :
    convHF h f (delta h 0) = f ↔ reflect f = f := by
  rw [convHF_right_delta_actual h hh f hf, phiInv_even_iff]

/-- Any subset supporting the specified right identity lies in the even algebra. -/
theorem even_algebra_maximal_v56_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (E : Set (Seq d)) (hm : ∀ f ∈ E, SeqMem h 1 f)
    (hu : ∀ f ∈ E, convHF h f (delta h 0) = f) :
    E ⊆ {f | reflect f = f} := by
  intro f hf
  exact (mixed_right_unit_even_v56_candidate h hh f (hm f hf)).mp (hu f hf)

/-- This is an actual inverse transport, in both directions; the Fourier
Wiener theorem is still needed to remove the inverse existence premise. -/
theorem hartley_inverse_iff_fourier_v56_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 1 f) :
    (∃ g : Seq d, SeqMem h 1 g ∧ convH h f g = delta h 0 ∧ convH h g f = delta h 0) ↔
    (∃ v : Seq d, SeqMem h 1 v ∧ convF h (phi f) v = delta h 0) := by
  constructor
  · rintro ⟨g,hg,H,_⟩
    refine ⟨phi g,phi_mem_one h hh g hg,?_⟩
    rw [← phi_convH_actual h hh f g hf hg,H,phi_delta_zero]
  · exact wiener_suffices_fourier_candidate h hh f hf

end Hartley
