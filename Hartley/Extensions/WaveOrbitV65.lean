import Hartley.Extensions.AllExponentEvolutionV64
import Hartley.Extensions.PDEEvolution

open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Hartley

/-- Complexification of the actual scalar cosine/sine derivative identities.
The scalar zero-frequency branch is covered by the earlier real lemmas. -/
theorem waveSymbol_derivatives_v65_candidate {d : ℕ} (h c t : ℝ) (hc : 0 < c)
    (y : Frequency d) :
    HasDerivAt (fun s => waveCosSymbol h c s y)
      ((-(c^2*omega h y):ℝ) • waveSinSymbol h c t y) t ∧
    HasDerivAt (fun s => waveSinSymbol h c s y) (waveCosSymbol h c t y) t := by
  have hC (s : ℝ) : ((waveCosSymbol h c s y).re:ℂ) = waveCosSymbol h c s y := by
    simp only [waveCosSymbol,Complex.ofReal_re]
  have hS (s : ℝ) : ((waveSinSymbol h c s y).re:ℂ) = waveSinSymbol h c s y := by
    by_cases E : omega h y = 0
    · simp only [waveSinSymbol,if_pos E,Complex.ofReal_re]
    · simp only [waveSinSymbol,if_neg E,Complex.ofReal_re]
  have C : (fun s : ℝ => ((waveCosSymbol h c s y).re:ℂ)) =
      fun s => waveCosSymbol h c s y := funext hC
  have S : (fun s : ℝ => ((waveSinSymbol h c s y).re:ℂ)) =
      fun s => waveSinSymbol h c s y := funext hS
  constructor
  · have H := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (wave_cos_system_candidate h c t hc y)
    change HasDerivAt (fun s : ℝ => ((waveCosSymbol h c s y).re:ℂ))
      ((-(c^2*omega h y)*(waveSinSymbol h c t y).re : ℝ):ℂ) t at H
    rw [C,Complex.ofReal_mul,hS t] at H
    simpa only [Complex.real_smul] using H
  · have H := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (wave_sin_derivative_candidate h c t hc y)
    change HasDerivAt (fun s : ℝ => ((waveSinSymbol h c s y).re:ℂ))
      ((waveCosSymbol h c t y).re:ℂ) t at H
    rw [S,hC t] at H
    exact H

/-- Fourier evaluation sends the actual coefficient-space wave block to
its scalar block. The second component is the initial-velocity channel. -/
theorem waveOrbit_fourier_v65_candidate {d : ℕ} (h c t : ℝ) (hh : 0 < h) (hc : 0 < c)
    (ht : 0 ≤ t) (y : Frequency d) (x z : FourierL1Carrier d) :
    heatFourierEval h hh y
      (boundedOrbitV59 (waveBlockV59 ((convolutionGeneratorV59 h hh).restrictScalars ℝ) c) (x,z) t).1 =
      waveCosSymbol h c t y * heatFourierEval h hh y x +
        waveSinSymbol h c t y * heatFourierEval h hh y z := by
  let A := (convolutionGeneratorV59 (d:=d) h hh).restrictScalars ℝ
  let B : ℂ →L[ℝ] ℂ := ((-(omega h y:ℂ)) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  let L := (heatFourierEval h hh y).restrictScalars ℝ
  let P : (FourierL1Carrier d × FourierL1Carrier d) →L[ℝ] (ℂ × ℂ) :=
    (L.comp (ContinuousLinearMap.fst ℝ _ _)).prod (L.comp (ContinuousLinearMap.snd ℝ _ _))
  have hP (v : FourierL1Carrier d × FourierL1Carrier d) :
      P (waveBlockV59 A c v) = waveBlockV59 B c (P v) := by
    rcases v with ⟨a,b⟩
    rw [waveBlock_apply_v59_candidate,waveBlock_apply_v59_candidate]
    change (L b,L (c^2 • A a)) = (L b,c^2 • B (L a))
    have J : L (A a) = B (L a) := by
      change heatFourierEval h hh y (convolutionGeneratorV59 h hh a) =
        -(omega h y : ℂ) * heatFourierEval h hh y a
      exact generator_Fourier_eval_v62_candidate h hh y a
    rw [map_smul,J]
  have H := boundedOrbit_intertwine_v61_candidate (waveBlockV59 A c) (waveBlockV59 B c)
    P hP (x,z) t ht
  let a := L x
  let b := L z
  let w : ℝ → ℂ := fun s => waveCosSymbol h c s y*a + waveSinSymbol h c s y*b
  let v : ℝ → ℂ := fun s => (-(c^2*omega h y):ℝ) • (waveSinSymbol h c s y*a) + waveCosSymbol h c s y*b
  have hw0 : w 0 = a := by simp [w,(wave_symbol_initial_candidate h c y).1,(wave_symbol_initial_candidate h c y).2]
  have hv0 : v 0 = b := by simp [v,(wave_symbol_initial_candidate h c y).1,(wave_symbol_initial_candidate h c y).2]
  have hw (s : ℝ) : HasDerivAt w (v s) s := by
    obtain ⟨D,E⟩ := waveSymbol_derivatives_v65_candidate h c s hc y
    convert (D.mul_const a).add (E.mul_const b) using 1 <;> simp [v,Complex.real_smul] <;> ring
  have hv (s : ℝ) : HasDerivAt v (c^2 • B (w s)) s := by
    obtain ⟨D,E⟩ := waveSymbol_derivatives_v65_candidate h c s hc y
    have J := ((E.mul_const a).const_smul (-(c^2*omega h y))).add (D.mul_const b)
    convert J using 1 <;> simp [w,B,Complex.real_smul] <;> push_cast <;> ring
  have K := waveBlock_unique_v61_candidate B c a b w v hw0 hv0 (fun s _ => hw s) (fun s _ => hv s) t ht
  have H1 := congrArg Prod.fst H
  have K1 := congrArg Prod.fst K
  change L (boundedOrbitV59 (waveBlockV59 A c) (x,z) t).1 =
    (boundedOrbitV59 (waveBlockV59 B c) (a,b) t).1 at H1
  change w t = (boundedOrbitV59 (waveBlockV59 B c) (a,b) t).1 at K1
  change L (boundedOrbitV59 (waveBlockV59 A c) (x,z) t).1 = w t
  exact H1.trans K1.symm

/-- Identify the actual cosine and sine kernels with the two unit-seeded
coefficient-space wave orbits. This uses Fourier injectivity, not a
finite-periodic approximation. -/
theorem waveKernel_orbit_v65_candidate {d : ℕ} (h c t : ℝ) (hh : 0 < h) (hc : 0 < c)
    (ht : 0 ≤ t) (hd : 0 < d) :
    let A := (convolutionGeneratorV59 (d:=d) h hh).restrictScalars ℝ
    let e := physicalL1Unit (d:=d) h hh
    physicalL1Sequence h (boundedOrbitV59 (waveBlockV59 A c) (e,0) t).1 = waveCosKernel h c t ∧
    physicalL1Sequence h (boundedOrbitV59 (waveBlockV59 A c) (0,e) t).1 = waveSinKernel h c t := by
  dsimp only
  have H := waveKernel_properties_v47_candidate (d:=d) h c t hh hc ht hd
  have he (y : Frequency d) : heatFourierEval h hh y (physicalL1Unit h hh) = 1 := by
    change fourier h (physicalL1Sequence h (physicalL1Unit h hh)) y = _
    rw [physicalL1Unit,physicalL1_left_candidate,fourier_delta_zero_candidate h hh]
  constructor
  · apply fourier_absolute_injective_candidate h hh _ _ (physicalL1Sequence_mem_candidate h hh _) H.1.1
    rw [H.1.2.2]
    funext y
    change heatFourierEval h hh y _ = _
    rw [waveOrbit_fourier_v65_candidate h c t hh hc ht,he,map_zero,mul_one,mul_zero,add_zero]
  · apply fourier_absolute_injective_candidate h hh _ _ (physicalL1Sequence_mem_candidate h hh _) H.2.1
    rw [H.2.2.2]
    funext y
    change heatFourierEval h hh y _ = _
    rw [waveOrbit_fourier_v65_candidate h c t hh hc ht,he,map_zero,mul_one,mul_zero,zero_add]

/-- An intertwiner between bounded generators also intertwines their wave blocks. -/
theorem waveBlock_intertwine_v65_candidate {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (A : E →L[ℝ] E) (B : F →L[ℝ] F) (L : E →L[ℝ] F)
    (hL : ∀ z, L (A z) = B (L z)) (c t : ℝ) (x z : E) (ht : 0 ≤ t) :
    L (boundedOrbitV59 (waveBlockV59 A c) (x,z) t).1 =
      (boundedOrbitV59 (waveBlockV59 B c) (L x,L z) t).1 := by
  let P : E × E →L[ℝ] F × F :=
    (L.comp (ContinuousLinearMap.fst ℝ E E)).prod (L.comp (ContinuousLinearMap.snd ℝ E E))
  have hP (v : E × E) : P (waveBlockV59 A c v) = waveBlockV59 B c (P v) := by
    rw [waveBlock_apply_v59_candidate,waveBlock_apply_v59_candidate]
    change (L v.2,L (c^2 • A v.1)) = (L v.2,c^2 • B (L v.1))
    rw [map_smul,hL]
  exact congrArg Prod.fst (boundedOrbit_intertwine_v61_candidate (waveBlockV59 A c)
    (waveBlockV59 B c) P hP (x,z) t ht)

/-- Actual wave solution on every weighted lp space, with no finite-support
density assumption. Apply the two kernel action intertwiners separately. -/
theorem waveSolution_orbit_lp_v65_candidate {d : ℕ} (h c t : ℝ) (hh : 0 < h) (hc : 0 < c)
    (ht : 0 ≤ t) (hd : 0 < d) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f g : PhysicalLpV61 d h p) :
    ((boundedOrbitV59 (waveBlockV59 ((physicalLaplacianV61 h hh p).restrictScalars ℝ) c) (f,g) t).1 : Seq d) =
      waveSolution h c (f : Seq d) (g : Seq d) t := by
  let A := (convolutionGeneratorV59 (d:=d) h hh).restrictScalars ℝ
  let B := (physicalLaplacianV61 (d:=d) h hh p).restrictScalars ℝ
  let e := physicalL1Unit (d:=d) h hh
  let Lf := (kernelActionV64 h hh p f).restrictScalars ℝ
  let Lg := (kernelActionV64 h hh p g).restrictScalars ℝ
  have F := waveBlock_intertwine_v65_candidate A B Lf
    (kernelAction_intertwine_v64_candidate h hh p f) c t e 0 ht
  have G := waveBlock_intertwine_v65_candidate A B Lg
    (kernelAction_intertwine_v64_candidate h hh p g) c t 0 e ht
  change kernelActionV64 h hh p f (boundedOrbitV59 (waveBlockV59 A c) (e,0) t).1 = _ at F
  change kernelActionV64 h hh p g (boundedOrbitV59 (waveBlockV59 A c) (0,e) t).1 = _ at G
  have Ef : Lf e = f := kernelAction_unit_v64_candidate h hh p f
  have Eg : Lg e = g := kernelAction_unit_v64_candidate h hh p g
  rw [Ef,map_zero] at F
  rw [Eg,map_zero] at G
  have H : boundedOrbitV59 (waveBlockV59 B c) (f,g) t =
      boundedOrbitV59 (waveBlockV59 B c) (f,0) t + boundedOrbitV59 (waveBlockV59 B c) (0,g) t := by
    rw [← show (f,0)+(0,g)=(f,g) by simp, boundedOrbitV59,map_add]
    rfl
  have H1 := congrArg Prod.fst H
  change (boundedOrbitV59 (waveBlockV59 B c) (f,g) t).1 =
    (boundedOrbitV59 (waveBlockV59 B c) (f,0) t).1 +
      (boundedOrbitV59 (waveBlockV59 B c) (0,g) t).1 at H1
  change ((boundedOrbitV59 (waveBlockV59 B c) (f,g) t).1 : Seq d) = _
  rw [H1,← F,← G]
  apply lattice_ae_eq_v61_candidate h hh
  filter_upwards [Lp.coeFn_add (kernelActionV64 h hh p f (boundedOrbitV59 (waveBlockV59 A c) (e,0) t).1)
    (kernelActionV64 h hh p g (boundedOrbitV59 (waveBlockV59 A c) (0,e) t).1)] with n hn
  rw [hn]
  have K := waveKernel_orbit_v65_candidate (d:=d) h c t hh hc ht hd
  simp only [Pi.add_apply,kernelAction_apply_v64_candidate]
  rw [K.1,K.2]
  rfl

/-- C2 evolution and uniqueness on the actual weighted lp carrier.
The Bessel integral and remaining printed kernel properties are separate. -/
theorem waveEquation_evolution_v65_candidate {d : ℕ} (h c : ℝ) (hh : 0 < h) (hc : 0 < c)
    (hd : 0 < d) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f g : PhysicalLpV61 d h p) :
    ∃ u v : ℝ → PhysicalLpV61 d h p,
      u 0 = f ∧ v 0 = g ∧ ContDiff ℝ 2 u ∧
      (∀ t, HasDerivAt u (v t) t ∧ HasDerivAt v (c^2 • physicalLaplacianV61 h hh p (u t)) t) ∧
      (∀ t ≥ 0, (u t : Seq d) = waveSolution h c (f : Seq d) (g : Seq d) t) ∧
      (∀ u' v' : ℝ → PhysicalLpV61 d h p, u' 0 = f → v' 0 = g →
        (∀ s ∈ Set.Ici (0:ℝ), HasDerivWithinAt u' (v' s) (Set.Ici 0) s) →
        (∀ s ∈ Set.Ici (0:ℝ), HasDerivWithinAt v' (c^2 • physicalLaplacianV61 h hh p (u' s)) (Set.Ici 0) s) →
        ∀ t ≥ 0, u' t = u t ∧ v' t = v t) := by
  let B := (physicalLaplacianV61 (d:=d) h hh p).restrictScalars ℝ
  let W := waveBlockV59 B c
  let U := boundedOrbitV59 W (f,g)
  let u : ℝ → PhysicalLpV61 d h p := fun t => (U t).1
  let v : ℝ → PhysicalLpV61 d h p := fun t => (U t).2
  have h0 : U 0 = (f,g) := boundedOrbit_zero_v59_candidate W (f,g)
  have hD (t : ℝ) : HasDerivAt u (v t) t ∧ HasDerivAt v (c^2 • B (u t)) t :=
    waveOrbit_derivatives_v59_candidate B c f g t
  have h0u : u 0 = f := congrArg Prod.fst h0
  have h0v : v 0 = g := congrArg Prod.snd h0
  refine ⟨u,v,h0u,h0v,?_,hD,?_,?_⟩
  · have hv : ContDiff ℝ 1 v := by
      apply contDiff_one_iff_deriv.mpr
      refine ⟨fun t => (hD t).2.differentiableAt,?_⟩
      have E : deriv v = fun t => c^2 • B (u t) := by funext t; exact (hD t).2.deriv
      rw [E]
      exact continuous_const.smul (B.continuous.comp (continuous_iff_continuousAt.mpr fun t => (hD t).1.continuousAt))
    have E : deriv u = v := by funext t; exact (hD t).1.deriv
    have HD : ContDiff ℝ 1 (deriv u) := by rw [E]; exact hv
    change ContDiff ℝ (1+1) u
    apply contDiff_succ_iff_deriv.mpr
    first | exact ⟨fun t => (hD t).1.differentiableAt,HD⟩
          | exact ⟨fun t => (hD t).1.differentiableAt,by simp,HD⟩
  · intro t ht; exact waveSolution_orbit_lp_v65_candidate h c t hh hc ht hd p f g
  · intro a b ha hb hA hB t ht
    have H := boundedOrbit_unique_halfline_v64_candidate W (f,g) (fun s => (a s,b s))
      (by simp [ha,hb]) (by
        intro s hs
        rw [waveBlock_apply_v59_candidate]
        exact (hA s hs).prodMk (hB s hs)) t ht
    exact ⟨congrArg Prod.fst H,congrArg Prod.snd H⟩

end Hartley
