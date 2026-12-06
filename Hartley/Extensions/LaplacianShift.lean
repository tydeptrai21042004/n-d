import Hartley.AbsoluteAlgebra
import Hartley.SpectralReduction

open MeasureTheory
open scoped BigOperators ENNReal
namespace Hartley

/-- The actual normalized delta at an arbitrary lattice point lies in l1. -/
theorem delta_shift_mem_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (m : Lattice d) :
    SeqMem h 1 (delta h m) := by
  classical
  have E : delta h m = ((Finsupp.single m (((h : ℂ)^d)⁻¹) : FinSeq d) : Seq d) := by
    funext n
    by_cases hn : n = m
    · subst n
      simp [delta]
    · simp [delta, hn]
  rw [E]
  exact finsupp_seqMem h hh 1 one_ne_zero _

/-- Translation is convolution with the physical normalized point mass. -/
theorem convF_delta_shift_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (m : Lattice d) (f : Seq d) : convF h (delta h m) f = fun n => f (n-m) := by
  classical
  funext n
  unfold convF
  rw [tsum_eq_single m]
  · simp only [delta, eq_self, if_true]
    have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hc),one_mul]
  · intro k hk
    simp [delta,hk]

/-- Physical Fourier transform of a translated normalized delta. -/
theorem fourier_delta_shift_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (m : Lattice d) (y : Frequency d) :
    fourier h (delta h m) y = fourierKernel (phase h m y) := by
  classical
  unfold fourier
  rw [tsum_eq_single m]
  · simp only [delta, eq_self, if_true]
    have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hc),one_mul]
  · intro k hk
    simp [delta,hk]

/-- Exact Fourier translation rule on the actual infinite weighted l1 space. -/
theorem fourier_shift_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (m : Lattice d)
    (f : Seq d) (hf : SeqMem h 1 f) :
    SeqMem h 1 (fun n => f (n-m)) ∧
      ∀ y, fourier h (fun n => f (n-m)) y = fourierKernel (phase h m y)*fourier h f y := by
  rw [← convF_delta_shift_candidate h hh m f]
  have hm := delta_shift_mem_candidate h hh m
  exact ⟨convF_mem_one h hh _ f hm hf,fun y => by
    rw [fourier_convolution_factorization h hh _ f hm hf y,fourier_delta_shift_candidate h hh m y]⟩

/-- The three-point scalar Fourier multiplier identity used by the Laplacian. -/
theorem laplace_character_pair_candidate (x : ℝ) :
    fourierKernel x + fourierKernel (-x) - 2 = (-4 * Real.sin (x/2)^2 : ℝ) := by
  have C : Real.cos x = 1 - 2*Real.sin (x/2)^2 := by
    have H := Real.cos_two_mul (x/2)
    rw [show 2*(x/2)=x by ring] at H
    nlinarith [Real.sin_sq_add_cos_sq (x/2)]
  have E : fourierKernel x + fourierKernel (-x) - 2 =
      ((2 * Real.cos x - 2 : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp [fourierKernel, Complex.exp_re, Complex.exp_im, Complex.mul_re,
        Complex.mul_im, Real.cos_neg, Real.sin_neg, Complex.cos_ofReal_re] <;> ring
  rw [E]
  exact congrArg (fun t : ℝ => (t : ℂ)) (by rw [C]; ring)

/-- The basis vector has exactly the single-coordinate physical phase. -/
theorem basis_phase_candidate {d : ℕ} (h : ℝ) (j : Fin d) (y : Frequency d) :
    phase h (basisVec j) y = h*y j := by
  classical
  unfold phase basisVec
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro k hk hne
    simp [hne]
  · simp

/-- Linearity on the genuine l1 domain, needed to combine translated copies. -/
theorem fourier_add_l1_v36_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f g : Seq d) (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) (y : Frequency d) :
    fourier h (f+g) y = fourier h f y + fourier h g y := by
  have A := (fourier_absolute h f (seqMem_one_summable h hh f hf) y).of_norm
  have B := (fourier_absolute h g (seqMem_one_summable h hh g hg) y).of_norm
  unfold fourier
  simp only [Pi.add_apply,add_mul]
  rw [A.tsum_add B,mul_add]

/-- Multiplication by a scalar commutes with the original transform series. -/
theorem fourier_smul_v36_candidate {d : ℕ} (h : ℝ) (c : ℂ)
    (f : Seq d) (y : Frequency d) :
    fourier h (c • f) y = c * fourier h f y := by
  unfold fourier
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,tsum_mul_left]
  ring

/-- Finite superposition of l1 sequences preserves membership and the transform. -/
theorem fourier_finset_sum_v36_candidate {d : ℕ} {J : Type*} (h : ℝ) (hh : 0 < h)
    (s : Finset J) (u : J → Seq d) (hu : ∀ j ∈ s, SeqMem h 1 (u j)) (y : Frequency d) :
    SeqMem h 1 (∑ j ∈ s, u j) ∧
      fourier h (∑ j ∈ s, u j) y = ∑ j ∈ s, fourier h (u j) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fourier,SeqMem]
  | @insert j s hj ih =>
    have H := ih (fun k hk => hu k (Finset.mem_insert_of_mem hk))
    have hjm := hu j (Finset.mem_insert_self j s)
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    refine ⟨hjm.add H.1, ?_⟩
    rw [fourier_add_l1_v36_candidate h hh _ _ hjm H.1 y, H.2]

/-- Exact l1 Fourier symbol of the original discrete Laplacian. The l2
operator extension, spectrum, and semigroup remain distinct obligations. -/
theorem laplacianSymbol_v36_candidate : Targets.LaplacianSymbol := by
  intro d h f hh hf y
  let u : Fin d → Seq d := fun j =>
    (fun n => f (n - (-basisVec j))) + (fun n => f (n-basisVec j)) + (-2 : ℂ) • f
  have hm (j : Fin d) : SeqMem h 1 (u j) := by
    have A := (fourier_shift_candidate h hh (-basisVec j) f hf).1
    have B := (fourier_shift_candidate h hh (basisVec j) f hf).1
    exact (A.add B).add (hf.const_smul (-2 : ℂ))
  have H (j : Fin d) : fourier h (u j) y =
      ((-4 * Real.sin (h*y j/2)^2 : ℝ) : ℂ)*fourier h f y := by
    have A := fourier_shift_candidate h hh (-basisVec j) f hf
    have B := fourier_shift_candidate h hh (basisVec j) f hf
    unfold u
    rw [fourier_add_l1_v36_candidate h hh _ _ (A.1.add B.1) (hf.const_smul (-2 : ℂ)),
      fourier_add_l1_v36_candidate h hh _ _ A.1 B.1,A.2 y,B.2 y,
      fourier_smul_v36_candidate,phase_neg_lattice,basis_phase_candidate]
    rw [show fourierKernel (-(h*y j))*fourier h f y + fourierKernel (h*y j)*fourier h f y +
        (-2 : ℂ)*fourier h f y =
        (fourierKernel (h*y j)+fourierKernel (-(h*y j))-2)*fourier h f y by ring,
      laplace_character_pair_candidate]
  have E : laplacian h f = ((h : ℂ)⁻¹ ^ 2) • (∑ j, u j) := by
    funext n
    unfold laplacian u
    simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.add_apply,sub_neg_eq_add]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [E,fourier_smul_v36_candidate,
    (fourier_finset_sum_v36_candidate h hh Finset.univ u (fun j _ => hm j) y).2]
  simp_rw [H]
  rw [← Finset.sum_mul]
  have S : (∑ j : Fin d, ((-4 * Real.sin (h*y j/2)^2 : ℝ) : ℂ)) =
      (-4 : ℂ) * ∑ j : Fin d, ((Real.sin (h*y j/2)^2 : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    push_cast
    ring
  rw [S]
  unfold omega
  push_cast
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp [hc]

end Hartley
