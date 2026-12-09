import Hartley.Extensions.HeatKernelSeries

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace Hartley

/-! V46: strict positivity by finite nearest-neighbour reachability.
This establishes positivity of the inverse Fourier kernel independently
of the still-open modified Bessel coefficient identity. -/

theorem delta_at_pos_v46_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (n : Lattice d) :
    0 < (delta h n n).re := by
  rw [delta,if_pos rfl,← Complex.ofReal_pow,← Complex.ofReal_inv,Complex.ofReal_re]
  positivity

/-- A positive real convolution has a strictly positive entry if one
absolutely summable term at the corresponding output is positive. -/
theorem positive_conv_entry_v46_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) (hfn : RealNonnegativeSeq f) (hgn : RealNonnegativeSeq g)
    (x y : Lattice d) (hx : 0 < (f x).re) (hy : 0 < (g y).re) :
    0 < (convF h f g (x+y)).re := by
  let a : Lattice d → ℝ := fun m => (f m).re * (g (x+y-m)).re
  have E (m : Lattice d) : f m * g (x+y-m) = (a m:ℂ) := by
    dsimp [a]; rw [Complex.ofReal_mul,realNonnegative_cast_candidate f hfn,realNonnegative_cast_candidate g hgn]
  have S := young_absolute_fourier h hh 1 1 1 (by norm_num [Targets.YoungAdmissible]) f g hf hg (x+y)
  have Sa : Summable a := by
    have H := S.hasSum.mapL Complex.reCLM
    have H' : (fun m => Complex.reCLM (f m * g (x+y-m))) = a := by funext m; rw [E]; simp
    rw [H'] at H
    exact H.summable
  have H : a x ≤ ∑' m, a m := by
    have Hs : (∑ m ∈ ({x} : Finset (Lattice d)), a m) ≤ ∑' m, a m :=
      Sa.sum_le_tsum _ (fun m _ => mul_nonneg (hfn m).1 (hgn (x+y-m)).1)
    simpa only [Finset.sum_singleton] using Hs
  have hp : 0 < a x := by
    dsimp [a]; rw [show x+y-x=y by abel]; exact mul_pos hx hy
  unfold convF
  simp_rw [E]
  rw [← Complex.ofReal_tsum,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_pos (pow_pos hh d) (hp.trans_le H)

/-- Both signed unit directions carry strictly positive jump mass. -/
theorem heatJump_step_pos_v46_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (j : Fin d) :
    0 < (heatJump h (basisVec j)).re ∧ 0 < (heatJump h (-basisVec j)).re := by
  classical
  have H (n : Lattice d) (hn : n = basisVec j ∨ n = -basisVec j) : 0 < (heatJump h n).re := by
    simp only [heatJump,Finset.sum_apply,Pi.add_apply]
    change 0 < Complex.reCLM (∑ j : Fin d, (delta h (basisVec j) n + delta h (-basisVec j) n))
    rw [map_sum]
    change 0 < ∑ j : Fin d, (delta h (basisVec j) n + delta h (-basisVec j) n).re
    simp only [Complex.add_re]
    have A : 0 < (delta h (basisVec j) n).re + (delta h (-basisVec j) n).re := by
      rcases hn with rfl | rfl
      · exact add_pos_of_pos_of_nonneg (delta_at_pos_v46_candidate h hh _) (delta_nonnegative_v45_candidate h hh _ _).1
      · exact add_pos_of_nonneg_of_pos (delta_nonnegative_v45_candidate h hh _ _).1 (delta_at_pos_v46_candidate h hh _)
    exact A.trans_le (Finset.single_le_sum (f := fun k : Fin d =>
      (delta h (basisVec k) n).re+(delta h (-basisVec k) n).re)
      (fun k _ => add_nonneg (delta_nonnegative_v45_candidate h hh _ _).1 (delta_nonnegative_v45_candidate h hh _ _).1) (Finset.mem_univ j))
  exact ⟨H _ (Or.inl rfl),H _ (Or.inr rfl)⟩

/-- Reachability means that some actual positive convolution power has
strictly positive value at the lattice point. -/
def heatReach {d : ℕ} (h : ℝ) (hh : 0 < h) (n : Lattice d) : Prop :=
  ∃ k : ℕ, 0 < (physicalL1Sequence h (heatJumpPower h hh k) n).re

theorem heatReach_zero_v46_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) : heatReach (d:=d) h hh 0 := by
  refine ⟨0,?_⟩
  rw [heatJumpPower,physicalL1Unit,physicalL1_left_candidate]
  exact delta_at_pos_v46_candidate h hh 0

theorem heatReach_step_v46_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (n v : Lattice d)
    (hn : heatReach h hh n) (hv : 0 < (heatJump h v).re) : heatReach h hh (v+n) := by
  obtain ⟨k,hk⟩ := hn
  refine ⟨k+1,?_⟩
  rw [heatJumpPower,physicalL1Product_sequence_candidate,physicalL1_left_candidate]
  exact positive_conv_entry_v46_candidate h hh _ _ (heatJump_mem_v45_candidate h hh)
    (physicalL1Sequence_mem_candidate h hh _) (heatJump_nonnegative_v45_candidate h hh)
    (heatJumpPower_nonnegative_v45_candidate h hh k) v n hv hk

/-- Integer induction gives an arbitrary number of steps in either sign. -/
theorem heatReach_coord_v46_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (n : Lattice d) (j : Fin d)
    (hn : heatReach h hh n) (z : ℤ) : heatReach h hh (z • basisVec j+n) := by
  have H := heatJump_step_pos_v46_candidate h hh j
  induction z using Int.induction_on with
  | zero => simpa using hn
  | succ z ih =>
    have T := heatReach_step_v46_candidate h hh _ _ ih H.1
    convert T using 1
    funext i
    simp [zsmul_eq_mul]
    ring
  | pred z ih =>
    have T := heatReach_step_v46_candidate h hh _ _ ih H.2
    convert T using 1
    funext i
    simp [zsmul_eq_mul]
    ring

/-- The coordinate basis spans the entire lattice, including dimension zero. -/
theorem heatReach_all_v46_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (n : Lattice d) : heatReach h hh n := by
  classical
  have H (s : Finset (Fin d)) : heatReach h hh (∑ j ∈ s, n j • basisVec j) := by
    induction s using Finset.induction_on with
    | empty => simpa using heatReach_zero_v46_candidate (d:=d) h hh
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact heatReach_coord_v46_candidate h hh _ j ih (n j)
  have E : (∑ j : Fin d, n j • basisVec j) = n := by
    funext k
    simp [Finset.sum_apply,basisVec,zsmul_eq_mul]
  rw [← E]
  exact H Finset.univ

/-- One strictly positive summand of the Poisson series is enough. -/
theorem heatKernel_strict_v46_candidate {d : ℕ} (h t : ℝ) (hh : 0 < h) (ht : 0 < t) (n : Lattice d) :
    0 < (heatKernel h t n).re := by
  let f := physicalL1Sequence h (heatSeriesCarrier (d:=d) h t hh)
  have hf := physicalL1Sequence_mem_candidate h hh (heatSeriesCarrier (d:=d) h t hh)
  have F : fourier h f = heatSymbol h t := heatSeries_symbol_v45_candidate h t hh ht.le
  have K : heatKernel (d:=d) h t = f := by
    rw [heatKernel,if_neg ht.ne',← F,inverseFourier_absolute_candidate h hh f hf]
  rw [K]
  change 0 < (heatCoordinateEval h hh n (heatSeriesCarrier h t hh)).re
  have H := (heatSeries_summable_v45_candidate (d:=d) h t hh ht.le).hasSum.mapL (heatCoordinateEval h hh n)
  unfold heatSeriesCarrier
  rw [map_smul,← H.tsum_eq]
  let a : ℕ → ℝ := fun k => (heatCoordinateEval h hh n (heatSeriesTerm (d:=d) h t hh k)).re
  have Sa : Summable a := (H.mapL Complex.reCLM).summable
  have A (k : ℕ) : a k = ((t/h^2)^k/(Nat.factorial k:ℝ))*(physicalL1Sequence h (heatJumpPower h hh k) n).re := by
    dsimp only [a]; rw [heatSeriesTerm,map_smul]
    change ((((t/h^2)^k/(Nat.factorial k:ℝ):ℝ):ℂ) * physicalL1Sequence h (heatJumpPower h hh k) n).re = _
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  obtain ⟨k,hk⟩ := heatReach_all_v46_candidate h hh n
  have hp : 0 < a k := by rw [A]; exact mul_pos (by positivity) hk
  have hs : 0 < ∑' k, a k := hp.trans_le (by
    simpa using Sa.sum_le_tsum ({k} : Finset ℕ) (fun j _ => by rw [A]; exact mul_nonneg (by positivity) (heatJumpPower_nonnegative_v45_candidate h hh j n).1))
  have E : (∑' k, heatCoordinateEval h hh n (heatSeriesTerm (d:=d) h t hh k)).re = ∑' k, a k := by
    exact (H.summable.hasSum.mapL Complex.reCLM).tsum_eq.symm
  simp only [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,E]
  exact mul_pos (Real.exp_pos _) hs

/-- The original full kernel-property target (not the Bessel identity). -/
theorem heatKernelProperties_v46_candidate : Targets.HeatKernelProperties := by
  intro d h t hh ht
  obtain ⟨hm,F⟩ := heatKernel_mem_symbol_v45_candidate (d:=d) h t hh ht.le
  exact ⟨hm,heatKernel_norm_v45_candidate h t hh ht.le,
    fun n => ⟨heatKernel_strict_v46_candidate h t hh ht n,(heatKernel_nonnegative_v45_candidate h t hh ht.le n).2⟩,F⟩

end Hartley
