import Hartley.Extensions.WienerV72
import Hartley.Extensions.SharpCompleteV74

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-- The separable transported norm is represented on the same complete
coefficient carrier as Fourier and joint Hartley convolution. -/
noncomputable def sepL1CoefficientsV75 {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) : FourierL1Carrier d :=
  physicalL1Coefficients h hh (tensorPhi f) (tensor_mem_one h hh f hf)

noncomputable def sepL1SequenceV75 {d : ℕ} (h : ℝ) (x : FourierL1Carrier d) : Seq d :=
  tensorPhiInv (physicalL1Sequence h x)

theorem sepL1_mem_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (x : FourierL1Carrier d) :
    SeqMem h 1 (sepL1SequenceV75 h x) :=
  tensorInv_mem_one h hh _ (physicalL1Sequence_mem_candidate h hh x)

theorem sepL1_left_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) (hf : SeqMem h 1 f) :
    sepL1SequenceV75 h (sepL1CoefficientsV75 h hh f hf) = f := by
  unfold sepL1SequenceV75 sepL1CoefficientsV75
  rw [physicalL1_left_candidate,tensor_inverse]

theorem sepL1_right_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (x : FourierL1Carrier d) :
    sepL1CoefficientsV75 h hh (sepL1SequenceV75 h x) (sepL1_mem_v75_candidate h hh x) = x := by
  unfold sepL1CoefficientsV75 sepL1SequenceV75
  simp only [tensor_inverse',physicalL1_right_candidate]

theorem sepL1_norm_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) (hf : SeqMem h 1 f) :
    ENNReal.ofReal ‖sepL1CoefficientsV75 h hh f hf‖ = transportedSepL1 h f :=
  physicalL1_norm_candidate h hh _ _

theorem sepL1_product_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) :
    sepL1CoefficientsV75 h hh (convSep h f g) (convSep_mem_one h hh f g hf hg) =
    physicalL1Product h hh (sepL1CoefficientsV75 h hh f hf) (sepL1CoefficientsV75 h hh g hg) := by
  apply physicalL1Sequence_injective_candidate h hh
  simp only [sepL1CoefficientsV75,physicalL1Product_sequence_candidate,physicalL1_left_candidate,convSep,tensor_inverse']

/-- The separable transport fixes the normalized unit in every dimension. -/
theorem tensor_delta_zero_v75_candidate {d : ℕ} (h : ℝ) :
    tensorPhi (delta h (0:Lattice d)) = delta h 0 := by
  have fixed (j : Fin d) : mix (flip j) (delta h (0:Lattice d)) = delta h 0 := by
    apply mix_even
    intro n
    have H : flip j n = 0 ↔ n = 0 := by
      constructor
      · intro E; have J := congrArg (flip j) E
        rw [flip_involutive j n,show flip j (0:Lattice d) = 0 by funext k; simp [flip]] at J
        exact J
      · intro E
        subst n
        funext k
        simp [flip]
    simp only [delta,H]
  have fold (l : List (Fin d)) : l.foldl (fun g j => mix (flip j) g) (delta h (0:Lattice d)) = delta h 0 := by
    induction l with
    | nil => rfl
    | cons j l ih => rw [List.foldl_cons,fixed,ih]
  exact fold _

theorem sep_unit_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) :
    convSep h (delta h 0) f = f ∧ convSep h f (delta h 0) = f := by
  constructor <;> unfold convSep <;> rw [tensor_delta_zero_v75_candidate]
  · rw [convF_delta_left h hh,tensor_inverse]
  · rw [convF_delta_right h hh,tensor_inverse]

/-- Continuous unital multiplicative functionals on the common Banach
carrier. The transported sequence coordinates are provided below. -/
def IsL1CharacterV75 {d : ℕ} (h : ℝ) (hh : 0 < h) (χ : FourierL1Carrier d →L[ℂ] ℂ) : Prop :=
  (∀ x y, χ (physicalL1Product h hh x y) = χ x*χ y) ∧ χ (physicalL1Unit h hh) = 1

theorem fourier_eval_character_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (y : Frequency d) :
    IsL1CharacterV75 h hh (heatFourierEval h hh y) := by
  constructor
  · intro x z
    change fourier h (physicalL1Sequence h (physicalL1Product h hh x z)) y = _
    rw [physicalL1Product_sequence_candidate]
    exact fourier_convolution_factorization h hh _ _ (physicalL1Sequence_mem_candidate h hh x)
      (physicalL1Sequence_mem_candidate h hh z) y
  · change fourier h (physicalL1Sequence h (physicalL1Unit h hh)) y = 1
    rw [physicalL1Unit,physicalL1_left_candidate,fourier_delta_zero_candidate h hh]

theorem fourier_character_iff_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (χ : FourierL1Carrier d →L[ℂ] ℂ) : IsL1CharacterV75 h hh χ ↔ ∃ y ∈ box d h, χ = heatFourierEval h hh y := by
  constructor
  · rintro ⟨hm,hu⟩
    obtain ⟨y,hy,E⟩ := character_fourier_v70_candidate h hh χ hm hu
    exact ⟨y,⟨fun j => by simpa [neg_div] using (hy j).1,fun j => (hy j).2⟩,E⟩
  · rintro ⟨y,hy,rfl⟩; exact fourier_eval_character_v75_candidate h hh y

/-- The same character, expressed in the two original Hartley coordinate
systems, is exactly evaluation of the respective transform. -/
theorem character_transport_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (χ : FourierL1Carrier d →L[ℂ] ℂ) : IsL1CharacterV75 h hh χ ↔
    ∃ y ∈ box d h, (∀ (f : Seq d) (hf : SeqMem h 1 f),
      χ (hartleyL1Coefficients h hh f hf) = jointHartley h f y ∧
      χ (sepL1CoefficientsV75 h hh f hf) = sepHartley h f y) := by
  constructor
  · intro H
    obtain ⟨y,hy,E⟩ := (fourier_character_iff_v75_candidate h hh χ).mp H
    refine ⟨y,hy,?_⟩
    intro f hf
    rw [E]
    constructor
    · change fourier h (physicalL1Sequence h (hartleyL1Coefficients h hh f hf)) y = _
      rw [hartleyL1Coefficients,physicalL1_left_candidate,joint_operator_weighted_l1 h hh f hf]
    · change fourier h (physicalL1Sequence h (sepL1CoefficientsV75 h hh f hf)) y = _
      rw [sepL1CoefficientsV75,physicalL1_left_candidate,sep_operator_l1 h f (seqMem_one_summable h hh f hf)]
  · rintro ⟨y,hy,H⟩
    apply (fourier_character_iff_v75_candidate h hh χ).mpr
    refine ⟨y,hy,?_⟩
    apply ContinuousLinearMap.ext
    intro x
    change χ x = fourier h (physicalL1Sequence h x) y
    have J := (H (hartleyL1Sequence h x) (hartleyL1Sequence_mem_candidate h hh x)).1
    rw [hartleyL1_right_candidate h hh x,joint_operator_weighted_l1 h hh _ (hartleyL1Sequence_mem_candidate h hh x)] at J
    rw [hartleyL1Sequence,phi_inverse'] at J
    exact J

/-- The even physical coefficient subspace is closed, hence complete with
its inherited norm. This does not require a new pointwise multiplication. -/
def evenCarrierV75 {d : ℕ} (h : ℝ) : Set (FourierL1Carrier d) :=
  {x | reflect (physicalL1Sequence h x) = physicalL1Sequence h x}

theorem evenCarrier_closed_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) :
    IsClosed (evenCarrierV75 (d:=d) h) := by
  have E : evenCarrierV75 (d:=d) h = ⋂ n : Lattice d,
      {x : FourierL1Carrier d | heatCoordinateEval h hh (-n) x = heatCoordinateEval h hh n x} := by
    ext x
    simp only [evenCarrierV75,Set.mem_setOf_eq,Set.mem_iInter]
    change reflect (physicalL1Sequence h x) = physicalL1Sequence h x ↔
      ∀ n : Lattice d, physicalL1Sequence h x (-n) = physicalL1Sequence h x n
    exact ⟨fun H n => congrFun H n,fun H => funext H⟩
  rw [E]
  exact isClosed_iInter (fun n => isClosed_eq (heatCoordinateEval h hh (-n)).continuous (heatCoordinateEval h hh n).continuous)

theorem evenCarrier_complete_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) :
    CompleteSpace (evenCarrierV75 (d:=d) h) :=
  (evenCarrier_closed_v75_candidate h hh).completeSpace_coe

end Hartley
