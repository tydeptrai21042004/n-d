import Hartley.Extensions.HeatKernelSeries
import Hartley.Extensions.TransportedNorm

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-- The original mixed Hartley solution and Fourier solution coincide on
all manuscript exponents; no restriction to finite support. -/
theorem heat_solution_mixed_v45_candidate {d : ℕ} (h κ t : ℝ) (hh : 0 < h)
    (hk : 0 < κ) (ht : 0 ≤ t) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (f : Seq d) (hf : SeqMem h p f) :
    convHF h (heatKernel h (κ*t)) f = heatSolution h κ f t := by
  have H := heatKernel_mem_symbol_v45_candidate (d:=d) h (κ*t) hh (mul_nonneg hk.le ht)
  exact (even_kernel_weighted h hh p (ne_of_gt (zero_lt_one.trans_le hp)) _ f H.1 hf
    (heatKernel_even_v45_candidate h (κ*t) hh (mul_nonneg hk.le ht))).2

theorem heat_solution_initial_v45_candidate {d : ℕ} (h κ : ℝ) (hh : 0 < h) (f : Seq d) :
    heatSolution h κ f 0 = f := by
  unfold heatSolution
  rw [mul_zero,heatKernel,if_pos rfl]
  exact convF_delta_left h hh f

theorem heat_solution_positive_v45_candidate {d : ℕ} (h κ t : ℝ) (hh : 0 < h)
    (hk : 0 < κ) (ht : 0 ≤ t) (f : Seq d) (hf : RealNonnegativeSeq f) :
    RealNonnegativeSeq (heatSolution h κ f t) :=
  convF_nonnegative_candidate h hh _ f (heatKernel_nonnegative_v45_candidate h (κ*t) hh (mul_nonneg hk.le ht)) hf

/-- Conservation of the actual complex weighted mass. -/
theorem heat_solution_mass_v45_candidate {d : ℕ} (h κ t : ℝ) (hh : 0 < h)
    (hk : 0 < κ) (ht : 0 ≤ t) (f : Seq d) (hf : SeqMem h 1 f) :
    (h:ℂ)^d * ∑' n, heatSolution h κ f t n = (h:ℂ)^d * ∑' n, f n := by
  obtain ⟨hm,F⟩ := heatKernel_mem_symbol_v45_candidate (d:=d) h (κ*t) hh (mul_nonneg hk.le ht)
  have H := convF_mass h hh (heatKernel h (κ*t)) f hm hf
  rw [← fourier_zero_mass h (heatKernel h (κ*t)),F] at H
  simpa [heatSolution,heatSymbol,omega] using H

/-- Pointwise generator identity on all sequences. Its convolution sum
is finite because the jump measure has finite support. -/
theorem laplacian_jump_v45_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) :
    laplacian h f = ((h:ℂ)⁻¹^2) • (convF h (heatJump h) f - (2*(d:ℂ)) • f) := by
  let u : Fin d → Seq d := fun j => delta h (basisVec j)+delta h (-basisVec j)
  have hm (j : Fin d) : SeqMem h 1 (u j) :=
    (delta_shift_mem_candidate h hh _).add (delta_shift_mem_candidate h hh _)
  have S (s : Finset (Fin d)) : convF h (∑ j ∈ s, u j) f = ∑ j ∈ s, convF h (u j) f := by
    classical
    induction s using Finset.induction_on with
    | empty => ext n; simp [convF]
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj,convF_add_left_candidate h hh _ _ f (hm j)
        (fourier_finset_sum_v36_candidate h hh s u (fun k _ => hm k) 0).1 hf,ih]
  have E (j : Fin d) : convF h (u j) f = (fun n => f (n-basisVec j)) + (fun n => f (n+basisVec j)) := by
    unfold u
    rw [convF_add_left_candidate h hh _ _ f (delta_shift_mem_candidate h hh _) (delta_shift_mem_candidate h hh _) hf,
      convF_delta_shift_candidate h hh,convF_delta_shift_candidate h hh]
    simp only [sub_neg_eq_add]
  funext n
  simp only [heatJump,show (fun j : Fin d => delta h (basisVec j)+delta h (-basisVec j)) = u from rfl,
    S,E,laplacian,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Finset.sum_apply,Pi.add_apply]
  congr 1
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  ring

/-- Consequence of the wave-kernel norm estimates, once the summability
and two kernel bounds have been proved. These premises are explicit. -/
theorem wave_bounds_from_kernels_v45_candidate {d : ℕ} (h c t : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (f g : Seq d) (hf : SeqMem h p f) (hg : SeqMem h p g)
    (hc : SeqMem h 1 (waveCosKernel (d:=d) h c t)) (hs : SeqMem h 1 (waveSinKernel (d:=d) h c t))
    (A B : ℝ≥0∞) (hA : seqNorm h 1 (waveCosKernel (d:=d) h c t) ≤ A)
    (hB : seqNorm h 1 (waveSinKernel (d:=d) h c t) ≤ B) :
    seqNorm h p (waveSolution h c f g t) ≤ A*seqNorm h p f + B*seqNorm h p g := by
  have ha : Targets.YoungAdmissible 1 p p := by simp [Targets.YoungAdmissible,hp]
  unfold waveSolution
  apply (seqNorm_add_bound h p hp _ _).trans
  exact add_le_add ((fourier_young_bound h hh 1 p p ha _ _ hc hf).trans (mul_le_mul_right' hA _))
    ((fourier_young_bound h hh 1 p p ha _ _ hs hg).trans (mul_le_mul_right' hB _))

end Hartley
