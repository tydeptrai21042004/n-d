import Hartley.JointTransport
import Hartley.SeriesAssociativity

open scoped ENNReal BigOperators
open MeasureTheory
namespace Hartley

/-- The normalized unit belongs to the genuine weighted sequence space. -/
theorem delta_mem_one {d : ℕ} (h : ℝ) (hh : 0 < h) : SeqMem h 1 (delta h (0 : Lattice d)) := by
  classical
  have E : delta h (0 : Lattice d) =
      ((Finsupp.single 0 (((h : ℂ)^d)⁻¹) : FinSeq d) : Seq d) := by
    funext n; by_cases hn : n = 0 <;> simp [delta,Finsupp.single_apply,hn,Ne.symm hn]
  rw [E]
  exact finsupp_seqMem h hh 1 (by norm_num) _

theorem phi_delta_zero {d : ℕ} (h : ℝ) : phi (delta h (0 : Lattice d)) = delta h 0 := by
  apply (phi_even_iff _).2
  funext n
  by_cases hn : n = 0 <;> simp [reflect,delta,hn]

theorem phi_convH_actual {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) :
    phi (convH h f g) = convF h (phi f) (phi g) := by
  rw [joint_transport_full h hh 1 1 1 young_one_one_one f g hf hg, phi_convHTransport]

theorem phi_convHF_actual {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) :
    phi (convHF h f g) = convF h f (phi g) := by
  rw [mixed_transport_full h hh 1 1 1 young_one_one_one f g hf hg, phi_convHFTransport]

theorem convH_assoc_actual {d : ℕ} (h : ℝ) (hh : 0 < h) (f g k : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) (hk : SeqMem h 1 k) :
    convH h (convH h f g) k = convH h f (convH h g k) := by
  apply (phiEquiv d).injective
  change phi _ = phi _
  rw [phi_convH_actual h hh _ k (convH_mem_one h hh f g hf hg) hk,
    phi_convH_actual h hh f _ hf (convH_mem_one h hh g k hg hk),
    phi_convH_actual h hh f g hf hg, phi_convH_actual h hh g k hg hk]
  exact convF_assoc_series h hh _ _ _ (phi_mem_one h hh f hf)
    (phi_mem_one h hh g hg) (phi_mem_one h hh k hk)

theorem convH_comm_actual {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) : convH h f g = convH h g f := by
  apply (phiEquiv d).injective
  change phi _ = phi _
  rw [phi_convH_actual h hh f g hf hg, phi_convH_actual h hh g f hg hf]
  exact convF_comm_series h _ _

theorem convH_unit_actual {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) (hf : SeqMem h 1 f) :
    convH h (delta h 0) f = f ∧ convH h f (delta h 0) = f := by
  have E : convH h (delta h 0) f = f := by
    apply (phiEquiv d).injective
    change phi _ = phi f
    rw [phi_convH_actual h hh _ f (delta_mem_one h hh) hf, phi_delta_zero,
      convF_delta_left h hh]
  exact ⟨E, (convH_comm_actual h hh f _ hf (delta_mem_one h hh)).trans E⟩

theorem convHF_left_unit_actual {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) : convHF h (delta h 0) f = f := by
  apply (phiEquiv d).injective
  change phi _ = phi f
  rw [phi_convHF_actual h hh _ f (delta_mem_one h hh) hf, convF_delta_left h hh]

theorem convHF_right_delta_actual {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) : convHF h f (delta h 0) = phiInv f := by
  rw [mixed_transport_full h hh 1 1 1 young_one_one_one f _ hf (delta_mem_one h hh)]
  unfold convHFTransport
  rw [phi_delta_zero, convF_delta_right h hh]

theorem convHF_double_delta_actual {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) : convHF h (convHF h f (delta h 0)) (delta h 0) = reflect f := by
  rw [convHF_right_delta_actual h hh _ (convHF_mem_one h hh f _ hf (delta_mem_one h hh)),
    convHF_right_delta_actual h hh f hf, phiInv_sq]

theorem convHF_module_actual {d : ℕ} (h : ℝ) (hh : 0 < h) (f g k : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) (hk : SeqMem h 1 k) :
    convHF h (convF h f g) k = convHF h f (convHF h g k) := by
  apply (phiEquiv d).injective
  change phi _ = phi _
  rw [phi_convHF_actual h hh _ k (convF_mem_one h hh f g hf hg) hk,
    phi_convHF_actual h hh f _ hf (convHF_mem_one h hh g k hg hk),
    phi_convHF_actual h hh g k hg hk]
  exact convF_assoc_series h hh f g _ hf hg (phi_mem_one h hh k hk)

/-- A noneven sequence rules out a right identity on the weighted l1 domain. -/
theorem convHF_no_right_unit_of_noneven {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) (hne : reflect f ≠ f) :
    ¬ ∃ e : Seq d, SeqMem h 1 e ∧ ∀ g, SeqMem h 1 g → convHF h g e = g := by
  rintro ⟨e,he,hu⟩
  have E := hu (delta h 0) (delta_mem_one h hh)
  rw [convHF_left_unit_actual h hh e he] at E
  have H := hu f hf
  rw [E,convHF_right_delta_actual h hh f hf] at H
  exact hne ((phiInv_even_iff f).1 H)

/-- Nonassociativity and noncommutativity follow from the same noneven witness. -/
theorem convHF_defects_of_noneven {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) (hne : reflect f ≠ f) :
    convHF h f (delta h 0) ≠ convHF h (delta h 0) f ∧
    convHF h (convHF h f (delta h 0)) (delta h 0) ≠
      convHF h f (convHF h (delta h 0) (delta h 0)) := by
  constructor
  · rw [convHF_right_delta_actual h hh f hf,convHF_left_unit_actual h hh f hf]
    exact fun E => hne ((phiInv_even_iff f).1 E)
  · rw [convHF_double_delta_actual h hh f hf,
      convHF_left_unit_actual h hh _ (delta_mem_one h hh),convHF_right_delta_actual h hh f hf]
    intro E
    have H := congrArg phi E
    have H' : phi (reflect f) = phiInv f := by
      rw [← phiInv_sq f,phi_inverse']
    rw [H',phi_inverse'] at H
    exact hne ((phiInv_even_iff f).1 H)

/-- Construct the manuscript's witness delta_{e₁} in every positive dimension. -/
theorem exists_noneven_mem_one (d : ℕ) (hd : 0 < d) (h : ℝ) (hh : 0 < h) :
    ∃ f : Seq d, SeqMem h 1 f ∧ reflect f ≠ f := by
  classical
  let j : Fin d := ⟨0,hd⟩
  let m : Lattice d := basisVec j
  let f : FinSeq d := Finsupp.single m 1
  refine ⟨f,finsupp_seqMem h hh 1 (by norm_num) f,?_⟩
  intro H
  have E := congrFun H m
  have hneg : -m ≠ m := by
    intro K
    have J := congrFun K j
    norm_num [m,basisVec] at J
  change f (-m) = f m at E
  simp [f,Finsupp.single_apply,hneg,Ne.symm hneg] at E

theorem convHF_no_right_unit (d : ℕ) (hd : 0 < d) (h : ℝ) (hh : 0 < h) :
    ¬ ∃ e : Seq d, SeqMem h 1 e ∧ ∀ g, SeqMem h 1 g → convHF h g e = g := by
  obtain ⟨f,hf,hn⟩ := exists_noneven_mem_one d hd h hh
  exact convHF_no_right_unit_of_noneven h hh f hf hn

end Hartley
