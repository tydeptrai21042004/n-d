import Hartley.PhysicalTotality
import Hartley.Extensions.EndpointRatios
import Hartley.Extensions.LaplacianShift

open scoped BigOperators ENNReal
namespace Hartley

/-- Every finite character polynomial has a genuine c00 Fourier preimage. -/
theorem characterPolynomial_fourier_preimage_candidate {d : ℕ} {P : Frequency d → ℂ}
    (hP : CharacterPolynomial d P) : ∃ f : FinSeq d, fourier 1 f = P := by
  classical
  induction hP with
  | zero => exact ⟨0,by funext y; simp [fourier]⟩
  | term n c =>
    refine ⟨Finsupp.single n c,?_⟩
    funext y
    unfold fourier
    simp only [Complex.ofReal_one,one_pow,one_mul]
    rw [tsum_eq_single n]
    · simp
    · intro j hj; simp [Ne.symm hj]
  | add hP hQ ihP ihQ =>
    obtain ⟨f,hf⟩ := ihP
    obtain ⟨g,hg⟩ := ihQ
    refine ⟨f+g,?_⟩
    funext y
    change fourier 1 ((f : Seq d)+(g : Seq d)) y = _
    rw [fourier_add_l1_v36_candidate 1 (by norm_num) _ _
      (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero f)
      (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero g),hf,hg]

/-- The same polynomial is realized by the joint Hartley transform, via
an explicit finitely supported inverse reflection. -/
theorem characterPolynomial_hartley_preimage_candidate {d : ℕ} {P : Frequency d → ℂ}
    (hP : CharacterPolynomial d P) : ∃ g : FinSeq d, jointHartley 1 g = P := by
  obtain ⟨f,hf⟩ := characterPolynomial_fourier_preimage_candidate hP
  let g := unmixFinsuppCandidate (fun n : Lattice d => -n) (fun n => neg_neg n) f
  refine ⟨g,?_⟩
  rw [joint_operator_weighted_l1 1 (by norm_num) _
    (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero g)]
  have E : (g : Seq d) = phiInv f := unmixFinsupp_apply_candidate _ _ _
  rw [E,phi_inverse',hf]

/-- The actual concentrating polynomial from eq:rhoN of the paper. -/
noncomputable def endpointProfile {d : ℕ} (j : Fin d) (N : ℕ) (y : Frequency d) : ℂ :=
  (((1+Real.cos (y j-Real.pi/4))^N : ℝ) : ℂ)

theorem shifted_cos_fourier_candidate (x : ℝ) :
    (Real.cos (x-Real.pi/4):ℂ) =
      (fourierKernel (-Real.pi/4)*fourierKernel x +
        fourierKernel (Real.pi/4)*fourierKernel (-x))/2 := by
  rw [← fourierKernel_add,← fourierKernel_add]
  have A : -Real.pi/4 + x = x - Real.pi/4 := by ring
  have B : Real.pi/4 + -x = -(x - Real.pi/4) := by ring
  rw [A, B, Complex.ofReal_cos]
  simp only [Complex.cos, fourierKernel, Complex.ofReal_neg, neg_neg]
  rw [add_comm]

theorem endpointProfile_polynomial_candidate {d : ℕ} (j : Fin d) (N : ℕ) :
    CharacterPolynomial d (endpointProfile j N) := by
  have H : CharacterPolynomial d (fun y =>
      (1:ℂ)*fourierKernel (phase 1 0 y) +
      (fourierKernel (-Real.pi/4)/2)*fourierKernel (phase 1 (basisVec j) y) +
      (fourierKernel (Real.pi/4)/2)*fourierKernel (phase 1 (-basisVec j) y)) :=
    CharacterPolynomial.add (CharacterPolynomial.add (CharacterPolynomial.term _ _)
      (CharacterPolynomial.term _ _)) (CharacterPolynomial.term _ _)
  have E : (fun y : Frequency d =>
      (1:ℂ)*fourierKernel (phase 1 0 y) +
      (fourierKernel (-Real.pi/4)/2)*fourierKernel (phase 1 (basisVec j) y) +
      (fourierKernel (Real.pi/4)/2)*fourierKernel (phase 1 (-basisVec j) y)) =
      fun y => ((1+Real.cos (y j-Real.pi/4):ℝ):ℂ) := by
    funext y
    simp only [basis_phase_candidate,one_mul,phase_neg_lattice]
    rw [show phase 1 (0 : Lattice d) y=0 by simp [phase],
      show fourierKernel 0=1 by simp [fourierKernel]]
    rw [Complex.ofReal_add,Complex.ofReal_one,shifted_cos_fourier_candidate]
    ring
  rw [E] at H
  have Epow : endpointProfile j N =
      (fun y : Frequency d => (((1 + Real.cos (y j - Real.pi/4) : ℝ) : ℂ) ^ N)) := by
    funext y
    unfold endpointProfile
    exact Complex.ofReal_pow _ _
  rw [Epow]
  exact charPoly_pow H N

/-- The concentrating witnesses required in both sharp endpoint arguments
exist in c00, and are nonzero. The exact moments and optimal constants
are separate proof obligations. -/
theorem endpointProfile_witnesses_candidate {d : ℕ} (j : Fin d) (N : ℕ) :
    ∃ f g : FinSeq d, f ≠ 0 ∧ g ≠ 0 ∧ fourier 1 f = endpointProfile j N ∧
      jointHartley 1 g = endpointProfile j N := by
  obtain ⟨f,hf⟩ := characterPolynomial_fourier_preimage_candidate (endpointProfile_polynomial_candidate j N)
  obtain ⟨g,hg⟩ := characterPolynomial_hartley_preimage_candidate (endpointProfile_polynomial_candidate j N)
  let y : Frequency d := fun _ => Real.pi/4
  have hp : endpointProfile j N y ≠ 0 := by simp [endpointProfile,y]
  refine ⟨f,g,?_,?_,hf,hg⟩
  · intro E
    rw [E] at hf
    apply hp
    rw [← hf]
    simp [fourier]
  · intro E
    rw [E] at hg
    apply hp
    rw [← hg]
    simp [jointHartley]

end Hartley
