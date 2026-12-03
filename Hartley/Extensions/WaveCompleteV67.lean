import Hartley.Extensions.WaveBesselV67
import Hartley.Extensions.WaveOrbitV65

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-- All printed wave-theorem clauses, using the weighted Lp carrier. The
second component v is the velocity; uniqueness is on the closed half-line
with right derivatives at zero. The l2 estimate is stated for arbitrary
sequences in l2, separately from the input exponent. -/
theorem waveEquationAll_v67_candidate (d : ℕ) (h c : ℝ) (hd : 0 < d) (hh : 0 < h) (hc : 0 < c) :
    (∀ t ≥ 0,
      SeqMem h 1 (waveCosKernel (d:=d) h c t) ∧ SeqMem h 1 (waveSinKernel (d:=d) h c t) ∧
      (∀ n : Lattice d, (waveCosKernel h c t n).im = 0 ∧ (waveSinKernel h c t n).im = 0) ∧
      reflect (waveCosKernel (d:=d) h c t) = waveCosKernel h c t ∧
      reflect (waveSinKernel (d:=d) h c t) = waveSinKernel h c t) ∧
    (∀ (p : ℝ≥0∞) (hp : 1 ≤ p),
      letI : Fact (1 ≤ p) := ⟨hp⟩
      ∀ f g : PhysicalLpV61 d h p,
      ∃ u v : ℝ → PhysicalLpV61 d h p,
      u 0 = f ∧ v 0 = g ∧ ContDiff ℝ 2 u ∧
      (∀ t, HasDerivAt u (v t) t ∧ HasDerivAt v (c^2 • physicalLaplacianV61 h hh p (u t)) t) ∧
      (∀ t ≥ 0, (u t : Seq d) = waveSolution h c (f : Seq d) (g : Seq d) t ∧
        convHF h (waveCosKernel h c t) (f : Seq d) + convHF h (waveSinKernel h c t) (g : Seq d) =
          waveSolution h c (f : Seq d) (g : Seq d) t ∧
        seqNorm h p (u t : Seq d) ≤ ENNReal.ofReal (Real.cosh (waveBeta d h c*t))*seqNorm h p (f : Seq d) +
          ENNReal.ofReal (Real.sinh (waveBeta d h c*t)/waveBeta d h c)*seqNorm h p (g : Seq d)) ∧
      (∀ a b : ℝ → PhysicalLpV61 d h p, a 0 = f → b 0 = g →
        (∀ s ∈ Set.Ici (0:ℝ), HasDerivWithinAt a (b s) (Set.Ici 0) s) →
        (∀ s ∈ Set.Ici (0:ℝ), HasDerivWithinAt b (c^2 • physicalLaplacianV61 h hh p (a s)) (Set.Ici 0) s) →
        ∀ t ≥ 0, a t = u t ∧ b t = v t)) ∧
    (∀ t ≥ 0, ∀ f g : Seq d, SeqMem h 2 f → SeqMem h 2 g →
      SeqMem h 2 (waveSolution h c f g t) ∧
      seqNorm h 2 (waveSolution h c f g t) ≤ seqNorm h 2 f + ENNReal.ofReal t * seqNorm h 2 g) ∧
    (∀ (t : ℝ) (n : Lattice 1), waveCosKernel h c t n = ((h⁻¹*besselJEven (n 0) (2*c*t/h)):ℝ)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    have K := waveKernel_properties_v47_candidate (d:=d) h c t hh hc ht hd
    have R := waveKernel_real_v49_candidate (d:=d) h c t hh hc ht hd
    have E := waveKernel_even_v47_candidate (d:=d) h c t hh hc ht hd
    exact ⟨K.1.1,K.2.1,fun n => ⟨R.1 n,R.2 n⟩,E.1,E.2⟩
  · intro p hp
    letI : Fact (1 ≤ p) := ⟨hp⟩
    intro f g
    obtain ⟨u,v,hu,hv,hC,hD,hK,hU⟩ := waveEquation_evolution_v65_candidate h c hh hc hd p f g
    refine ⟨u,v,hu,hv,hC,hD,?_,hU⟩
    intro t ht
    have hf : SeqMem h p (f : Seq d) := Lp.memLp f
    have hg : SeqMem h p (g : Seq d) := Lp.memLp g
    refine ⟨hK t ht,waveSolution_mixed_v47_candidate h c t hh hc ht hd p hp _ _ hf hg,?_⟩
    rw [hK t ht]
    exact waveBounds_v47_candidate d h c t p _ _ hd hh hc ht hp hf hg
  · intro t ht f g hf hg
    exact waveSolution_L2_v49_candidate h c t hh hc ht hd f g hf hg
  · intro t n
    exact waveBesselIdentity_v67_candidate h c t n hh hc

end Hartley
