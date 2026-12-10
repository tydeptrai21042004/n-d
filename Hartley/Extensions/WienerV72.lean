import Hartley.Extensions.CharacterBasisV70
import Hartley.Extensions.AlgebraClosureV56
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Algebra.Ring.MinimalAxioms

open scoped ENNReal
namespace Hartley

/-! The scoped instances below are confined to this proof. The underlying
Banach space is exactly the normalized coefficient carrier, and multiplication
is the already defined physical convolution. No global pointwise lp instances
are replaced. The nonunit-character implication uses Mathlib's general
commutative complex Banach algebra theorem. -/

theorem fourier_wiener_v72_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 1 f)
    (H : ∀ y ∈ box d h, fourier h f y ≠ 0) :
    ∃ g : Seq d, SeqMem h 1 g ∧ convF h f g = delta h 0 := by
  classical
  let A := FourierL1Carrier d
  let R : CommRing A := {
    __ := (inferInstance : AddCommGroup A)
    mul := physicalL1Product h hh
    one := physicalL1Unit h hh
    mul_assoc := physicalL1Product_assoc_candidate h hh
    mul_comm := physicalL1Product_comm_candidate h hh
    one_mul := fun x => (physicalL1Unit_laws_candidate h hh x).1
    mul_one := fun x => (physicalL1Unit_laws_candidate h hh x).2
    left_distrib := physicalL1Product_add_right_v48_candidate h hh
    right_distrib := physicalL1Product_add_v48_candidate h hh
    zero_mul := by
      intro x
      have E := physicalL1Product_add_v48_candidate h hh (0:A) 0 x
      rw [zero_add] at E
      have J : physicalL1Product h hh 0 x + 0 = physicalL1Product h hh 0 x + physicalL1Product h hh 0 x := by simpa only [add_zero] using E
      exact (add_left_cancel J).symm
    mul_zero := by
      intro x
      change physicalL1Product h hh x 0 = 0
      rw [physicalL1Product_comm_candidate h hh x 0]
      have E := physicalL1Product_add_v48_candidate h hh (0:A) 0 x
      rw [zero_add] at E
      have J : physicalL1Product h hh 0 x + 0 = physicalL1Product h hh 0 x + physicalL1Product h hh 0 x := by simpa only [add_zero] using E
      exact (add_left_cancel J).symm }
  letI : NormedCommRing A := {
    __ := (inferInstance : NormedAddCommGroup A)
    __ := R
    norm_mul_le := physicalL1Product_norm_candidate h hh }
  let alg : Algebra ℂ A := Algebra.ofModule
    (fun c x y => (physicalL1Product_smul_v48_candidate h hh c x y))
    (fun c x y => (physicalL1Product_smul_right_v48_candidate h hh c x y))
  letI : NormedAlgebra ℂ A := {
    __ := alg
    norm_smul_le := fun c x => le_of_eq (norm_smul c x) }
  let x : A := physicalL1Coefficients h hh f hf
  have hu : IsUnit x := by
    by_contra hn
    obtain ⟨χ,hχx⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hn
    let ψ : A →ₐ[ℂ] ℂ := WeakDual.CharacterSpace.equivAlgHom χ
    let φ : A →L[ℂ] ℂ := ψ.toContinuousLinearMap
    have hmul (u v : A) : φ (physicalL1Product h hh u v) = φ u * φ v := ψ.map_mul u v
    have hunit : φ (physicalL1Unit h hh) = 1 := ψ.map_one
    have hz : φ x = 0 := by
      change ψ x = 0
      rw [show ψ x = χ x from congrFun (WeakDual.CharacterSpace.equivAlgHom_coe χ) x]
      exact hχx
    obtain ⟨y,hy,E⟩ := character_fourier_v70_candidate h hh φ hmul hunit
    have hybox : y ∈ box d h := ⟨fun j => by simpa [neg_div] using (hy j).1,fun j => (hy j).2⟩
    have Z := congrArg (fun T : FourierL1Carrier d →L[ℂ] ℂ => T x) E
    change φ x = fourier h (physicalL1Sequence h x) y at Z
    rw [hz,show physicalL1Sequence h x = f from physicalL1_left_candidate h hh f hf] at Z
    exact H y hybox Z.symm
  obtain ⟨u,hu⟩ := hu
  let v : A := (↑(u⁻¹) : A)
  have E : physicalL1Product h hh x v = physicalL1Unit h hh := by
    change x * (↑(u⁻¹) : A) = 1
    rw [← hu]
    exact u.mul_inv
  let g := physicalL1Sequence h v
  refine ⟨g,physicalL1Sequence_mem_candidate h hh v,?_⟩
  have J := congrArg (physicalL1Sequence h) E
  rw [physicalL1Product_sequence_candidate h hh,show physicalL1Sequence h x = f from physicalL1_left_candidate h hh f hf,
    physicalL1Unit,physicalL1_left_candidate] at J
  exact J

/-- Both implications of the original weighted Hartley Wiener target. -/
theorem wiener_v72_candidate : Targets.Wiener := by
  intro d h f hd hh hf
  constructor
  · rintro ⟨g,hg,E,_⟩ y hy
    exact wiener_necessary_candidate h hh f g hf hg E y
  · intro H
    apply wiener_suffices_fourier_candidate h hh f hf
    apply fourier_wiener_v72_candidate h hh (phi f) (phi_mem_one h hh f hf)
    intro y hy
    rw [← joint_operator_weighted_l1 h hh f hf]
    exact H y hy

/-- Exact inverse norm without coefficient summation: the inverse equation
bounds the norm from above, and a norm-one character attaining the negative
extremum bounds it from below. This is an ingredient for the printed f_t
example, not yet its full lattice instantiation. -/
theorem inverse_norm_extremal_character_v73_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (x u : FourierL1Carrier d) (hx : ‖x‖ < 1)
    (χ : FourierL1Carrier d →L[ℂ] ℂ)
    (hχ : ∀ a b, χ (physicalL1Product h hh a b) = χ a * χ b)
    (hunit : χ (physicalL1Unit h hh) = 1)
    (hext : χ x = -(‖x‖:ℂ))
    (hinv : physicalL1Product h hh (physicalL1Unit h hh+x) u = physicalL1Unit h hh) :
    ‖u‖ = 1/(1-‖x‖) := by
  have E := hinv
  rw [physicalL1Product_add_v48_candidate h hh,
    (physicalL1Unit_laws_candidate h hh u).1] at E
  have U : u = physicalL1Unit h hh - physicalL1Product h hh x u := by
    exact eq_sub_of_add_eq E
  have B : ‖u‖ ≤ 1 + ‖x‖*‖u‖ := by
    calc
      ‖u‖ = ‖physicalL1Unit h hh - physicalL1Product h hh x u‖ := congrArg norm U
      _ ≤ ‖physicalL1Unit h hh‖ + ‖physicalL1Product h hh x u‖ := norm_sub_le _ _
      _ ≤ _ := by rw [physicalL1Unit_norm_v48_candidate]; exact add_le_add_left (physicalL1Product_norm_candidate h hh x u) 1
  have hden : 0 < 1-‖x‖ := sub_pos.mpr hx
  have upper : ‖u‖ ≤ 1/(1-‖x‖) := (le_div_iff₀ hden).mpr (by nlinarith [B])
  have V := congrArg χ hinv
  rw [hχ,map_add,hunit,hext] at V
  have V' : ((1-‖x‖:ℝ):ℂ)*χ u = 1 := by push_cast; simpa [sub_eq_add_neg] using V
  have N := congrArg norm V'
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hden,norm_one] at N
  have low : 1/(1-‖x‖) ≤ ‖u‖ := by
    apply (div_le_iff₀ hden).mpr
    calc
      1 = (1-‖x‖)*‖χ u‖ := N.symm
      _ ≤ (1-‖x‖)*‖u‖ := mul_le_mul_of_nonneg_left
        (character_contractive_v68_candidate h hh χ hχ hunit u) hden.le
      _ = ‖u‖*(1-‖x‖) := mul_comm _ _
  exact le_antisymm upper low

end Hartley
