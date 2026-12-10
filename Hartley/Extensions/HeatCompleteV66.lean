import Hartley.Extensions.BesselPhysicalV66
import Hartley.Extensions.HeatStrictPositive

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-- Operator exponential identification on the actual physical Hilbert
space, via the all-exponent kernel action with p=2. -/
theorem heatKernel_L2_exponential_v66_candidate {d : ℕ} (h t : ℝ) (hh : 0 < h) (ht : 0 ≤ t)
    (f : Seq d) (hf : SeqMem h 2 f) :
    letI : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    let x : PhysicalLpV61 d h 2 := hf.toLp f
    ((boundedOrbitV59 ((physicalLaplacianV61 h hh 2).restrictScalars ℝ) x t : PhysicalLpV61 d h 2) : Seq d) =
      convF h f (heatKernel h t) ∧
    seqNorm h 2 (convF h f (heatKernel h t)) ≤ seqNorm h 2 f := by
  dsimp only
  letI : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let x : PhysicalLpV61 d h 2 := hf.toLp f
  have hx : (x : Seq d) = f := physicalLp_toLp_apply_v61_candidate h hh 2 f hf
  constructor
  · have H := heatSolution_orbit_lp_v64_candidate h 1 t hh zero_lt_one ht 2 x
    rw [hx] at H
    simp only [one_mul,heatSolution] at H
    rw [convF_comm_series h (heatKernel h t) f] at H
    exact H
  · exact (heatKernel_L2_two_sided_v49_candidate h t hh ht f hf).2

/-- Combined source candidate for the original heat-kernel proposition.
The statements include the Bessel expression, strict positivity, l1 mass,
Fourier transform, semigroup and the actual L2 operator exponential. -/
theorem heatKernelAll_v66_candidate (d : ℕ) (h : ℝ) (hd : 0 < d) (hh : 0 < h) :
    (heatKernel (d:=d) h 0 = delta h 0) ∧
    (∀ t > 0, heatKernel (d:=d) h t = heatBessel h t ∧
      SeqMem h 1 (heatKernel (d:=d) h t) ∧ seqNorm h 1 (heatKernel (d:=d) h t) = 1 ∧
      (∀ n, 0 < (heatKernel (d:=d) h t n).re ∧ (heatKernel (d:=d) h t n).im = 0) ∧
      fourier h (heatKernel (d:=d) h t) = heatSymbol h t) ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → convF h (heatKernel (d:=d) h s) (heatKernel h t) = heatKernel h (s+t)) ∧
    (∀ t ≥ 0, ∀ (f : Seq d) (hf : SeqMem h 2 f),
      letI : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
      let x : PhysicalLpV61 d h 2 := hf.toLp f
      ((boundedOrbitV59 ((physicalLaplacianV61 h hh 2).restrictScalars ℝ) x t : PhysicalLpV61 d h 2) : Seq d) =
        convF h f (heatKernel h t) ∧
      seqNorm h 2 (convF h f (heatKernel h t)) ≤ seqNorm h 2 f) := by
  refine ⟨by simp [heatKernel],?_,?_,?_⟩
  · intro t ht
    exact ⟨heatBesselIdentity_v66_candidate d h t hd hh ht, heatKernelProperties_v46_candidate d h t hh ht⟩
  · intro s t hs ht
    exact heatSemigroup_v45_candidate d h s t hh hs ht
  · intro t ht f hf
    exact heatKernel_L2_exponential_v66_candidate h t hh ht f hf

end Hartley
