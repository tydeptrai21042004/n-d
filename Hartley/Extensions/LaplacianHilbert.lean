import Hartley.Extensions.PDEHilbertComplete
import Hartley.Extensions.LaplacianReflection

open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Hartley

/-- Finite superposition of normalized point masses can be convolved with
an arbitrary sequence, including sequences outside l1. -/
theorem convF_finite_delta_sum_v50_candidate {d : ℕ} {J : Type*} (h : ℝ) (hh : 0 < h)
    (s : Finset J) (v : J → Lattice d) (a : J → ℂ) (f : Seq d) :
    convF h (∑ j ∈ s, a j • delta h (v j)) f = ∑ j ∈ s, a j • (fun n => f (n-v j)) := by
  classical
  funext n
  unfold convF
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  have H (j : J) : Summable (fun m : Lattice d => a j * delta h (v j) m * f (n-m)) := by
    apply summable_of_ne_finset_zero (s := {v j})
    intro m hm
    simp [delta,show m ≠ v j by simpa using hm]
  rw [tsum_finite_sign_exchange_candidate _ _ (fun j _ => H j), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [tsum_eq_single (v j)]
  · simp only [delta, eq_self, if_true]
    have hz : (h:ℂ)^d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hh.ne')
    field_simp [hz]
  · intro m hm; simp [delta,hm]

/-- The generator is an explicitly supported convolution kernel. -/
noncomputable def latticeGenerator {d : ℕ} (h : ℝ) : Seq d :=
  ((h:ℂ)⁻¹^2) • (∑ j : Fin d, (delta h (basisVec j) + delta h (-basisVec j) - (2:ℂ) • delta h 0))

theorem latticeGenerator_mem_v50_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) :
    SeqMem h 1 (latticeGenerator (d:=d) h) := by
  let u : Fin d → Seq d := fun j =>
    delta h (basisVec j) + delta h (-basisVec j) - (2:ℂ) • delta h 0
  have hu (j : Fin d) : SeqMem h 1 (u j) := by
    exact ((delta_shift_mem_candidate h hh (basisVec j)).add
      (delta_shift_mem_candidate h hh (-basisVec j))).sub
      ((delta_mem_one (d:=d) h hh).const_smul (2:ℂ))
  have hs : SeqMem h 1 (∑ j : Fin d, u j) :=
    (fourier_finset_sum_v36_candidate h hh Finset.univ u
      (fun j _ => hu j) (0 : Frequency d)).1
  exact hs.const_smul ((h:ℂ)⁻¹^2)

/-- Three terms per coordinate, with the repeated origin kept as a separate
term; finite superposition is valid even when the second input is in lp∞. -/
theorem latticeGenerator_conv_v50_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) :
    convF h (latticeGenerator h) f = laplacian h f := by
  classical
  let v : Fin d × Fin 3 → Lattice d := fun j => if j.2=0 then basisVec j.1 else if j.2=1 then -basisVec j.1 else 0
  let a : Fin d × Fin 3 → ℂ := fun j => ((h:ℂ)⁻¹^2) * (if j.2=2 then -2 else 1)
  have E : latticeGenerator (d:=d) h = ∑ j ∈ (Finset.univ : Finset (Fin d × Fin 3)), a j • delta h (v j) := by
    funext n
    rw [Fintype.sum_prod_type]
    simp only [latticeGenerator,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Pi.add_apply,Pi.sub_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Fin.sum_univ_three]
    simp [v,a]
    ring
  rw [E,convF_finite_delta_sum_v50_candidate h hh _ v a f]
  funext n
  rw [Fintype.sum_prod_type]
  simp only [laplacian,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Fin.sum_univ_three]
  simp [v,a,sub_neg_eq_add]
  ring

theorem latticeGenerator_symbol_v50_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) :
    fourier h (latticeGenerator (d:=d) h) = fun y => -(omega h y:ℂ) := by
  have E := latticeGenerator_conv_v50_candidate h hh (delta h (0:Lattice d))
  rw [convF_delta_right h hh] at E
  rw [E]
  funext y
  rw [laplacianSymbol_v36_candidate d h _ hh (delta_mem_one h hh),fourier_delta_zero_candidate h hh]
  simp

/-- Actual Hilbert-space multiplier relation on the entire weighted l2 domain. -/
theorem laplacian_Fourier_L2_v50_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) (hf : SeqMem h 2 f) :
    hilbertTransform .fourier h hh (laplacian h f) =ᵐ[freqMeasure d h]
      fun y => -(omega h y:ℂ) * hilbertTransform .fourier h hh f y := by
  rw [← latticeGenerator_conv_v50_candidate h hh f,convF_comm_series h (latticeGenerator h) f]
  have H := fourier_hilbert_multiplier_candidate h hh f (latticeGenerator h) hf (latticeGenerator_mem_v50_candidate h hh)
  filter_upwards [H] with y hy
  rw [hy,latticeGenerator_symbol_v50_candidate h hh,mul_comm]

theorem laplacian_Joint_L2_v50_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) (hf : SeqMem h 2 f) :
    hilbertTransform .joint h hh (laplacian h f) =ᵐ[freqMeasure d h]
      fun y => -(omega h y:ℂ) * hilbertTransform .joint h hh f y := by
  have hm := latticeGenerator_mem_v50_candidate (d:=d) h hh
  have he : reflect (latticeGenerator (d:=d) h) = latticeGenerator h := by
    apply fourier_absolute_injective_candidate h hh _ _ (seqMem_reflect h hh 1 one_ne_zero _ hm) hm
    funext y
    rw [fourier_reflect,latticeGenerator_symbol_v50_candidate h hh]
    change -(omega h (-y):ℂ) = -(omega h y:ℂ)
    rw [omega_even]
  rw [← latticeGenerator_conv_v50_candidate h hh f,convF_comm_series h (latticeGenerator h) f]
  have H := even_kernel_joint_L2_v49_candidate h hh f (latticeGenerator h) hf hm he
  simpa only [latticeGenerator_symbol_v50_candidate h hh] using H

end Hartley
