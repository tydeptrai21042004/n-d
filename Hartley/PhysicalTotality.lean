import Hartley.PhysicalTorus
import Hartley.HYTransfer

open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology InnerProductSpace
namespace Hartley
noncomputable section

attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 2000000 in
/-- Annihilating every physical Fourier character forces a genuine physical
L² function to vanish. The quotient representation is built, not assumed. -/
theorem physical_fourier_total_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (G : PhysicalL2 d h)
    (H : ∀ n : Lattice d, inner ℂ (physicalKernelVector .fourier h hh n) G = 0) : G = 0 := by
  have hw : ENNReal.ofReal (h^d) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hh d))
  have hs := physicalSection_preserving_candidate d h hh
  have hq := physicalQuotient_preserving_candidate d h hh
  have hp : MemLp (G : Frequency d → ℂ) 2 (physicalProbability d h) :=
    (Lp.memLp G).smul_measure ENNReal.ofReal_ne_top
  let g : UnitTorusL2 d := (hp.comp_measurePreserving hs).toLp (G ∘ physicalSection h)
  have hg : (g : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] G ∘ physicalSection h := MemLp.coeFn_toLp _
  have hcomp : (fun y => g (physicalQuotient h y)) =ᵐ[physicalProbability d h] G := by
    filter_upwards [hq.quasiMeasurePreserving.ae hg, physicalSection_left_ae_candidate d h hh] with y hy hy'
    simpa [Function.comp_apply, hy'] using hy
  have hcoeff : ∀ n : Lattice d, (torusBasis d).repr g n = 0 := by
    intro n
    rw [torusBasis_coefficient, UnitAddTorus.mFourierCoeff]
    let A : UnitAddTorus (Fin d) → ℂ := fun z => UnitAddTorus.mFourier (-n) z * g z
    have hA : AEStronglyMeasurable A volume :=
      (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable.mul
        (Lp.memLp g).aestronglyMeasurable
    change (∫ z, A z) = 0
    rw [← hq.map_eq, integral_map hq.aemeasurable (by rwa [hq.map_eq])]
    have E : (fun y => A (physicalQuotient h y)) =ᵐ[physicalProbability d h]
        fun y => G y * (starRingEnd ℂ) (unitHilbertKernel .fourier (-n) (physicalDilation h y)) := by
      filter_upwards [hcomp] with y hy
      simp only [A, hy, quotient_fourier_kernel_candidate, unitHilbertKernel, phase_neg_lattice,
        fourier_kernel_conjugate, neg_neg, mul_comm]
    rw [integral_congr_ae E]
    have J := H (-n)
    rw [physicalCoefficient_integral_candidate] at J
    have hsqrt : (Real.sqrt (h^d) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (pow_pos hh d)).ne'
    have J0 := (mul_eq_zero.mp J).resolve_left hsqrt
    rw [physicalProbability, integral_smul_measure, J0, smul_zero]
  have hz : g = 0 := by
    apply (torusBasis d).repr.injective
    ext n
    simpa using hcoeff n
  have ha : (G : Frequency d → ℂ) =ᵐ[physicalProbability d h] 0 := by
    have H0 : (g : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] 0 := by
      rw [hz]; exact Lp.coeFn_zero _ _ _
    have Hq0 : (fun y => g (physicalQuotient h y)) =ᵐ[physicalProbability d h]
        (0 : Frequency d → ℂ) := by
      filter_upwards [hq.quasiMeasurePreserving.ae H0] with y hy
      exact hy
    filter_upwards [hcomp, Hq0] with y hy hy0
    exact hy.symm.trans hy0
  apply Lp.ext
  have ha' : (G : Frequency d → ℂ) =ᵐ[freqMeasure d h] 0 := by
    unfold physicalProbability at ha
    first
    | exact (Measure.ae_ennreal_smul_measure_iff hw).mp ha
    | exact (Measure.ae_smul_measure_iff hw).mp ha
    | rw [Filter.EventuallyEq, ae_iff] at ha ⊢
      simpa only [Measure.smul_apply, smul_eq_mul, mul_eq_zero, hw, false_or] using ha
  exact ha'.trans (Lp.coeFn_zero _ _ _).symm

/-- A closed span with zero annihilator is the full Hilbert space. Use the
orthogonal projection onto the closed span explicitly. -/
theorem total_span_candidate {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (v : I → E)
    (H : ∀ x : E, (∀ i, inner ℂ (v i) x = 0) → x = 0) :
    ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
  let K := (Submodule.span ℂ (Set.range v)).topologicalClosure
  letI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  intro x hx
  have hr : x - K.starProjection x = 0 := by
    apply H
    intro i
    have hv : v i ∈ K := Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))
    exact K.sub_starProjection_mem_orthogonal x (v i) hv
  have E : x = K.starProjection x := sub_eq_zero.mp hr
  rw [E]
  exact (K.orthogonalProjection x).property

theorem physical_fourier_density_candidate (d : ℕ) (h : ℝ) (hh : 0 < h) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (physicalKernelVector (d := d) .fourier h hh))).topologicalClosure :=
  total_span_candidate _ (physical_fourier_total_candidate h hh)

/-- Finitely supported inverse reflection: explicit support, not an arbitrary
inverse function with an assumed finite support. -/
noncomputable def unmixFinsuppCandidate {d : ℕ} (r : Lattice d → Lattice d)
    (hr : Function.Involutive r) (f : FinSeq d) : FinSeq d := by
  classical
  refine (⟨f.support ∪ f.support.image r, unmix r f, ?_⟩ : SupportedInput (Lattice d)).toFinsupp
  intro n hn
  have H : n ∉ f.support ∧ n ∉ f.support.image r := by simpa using hn
  have J : r n ∉ f.support := fun he => H.2 (Finset.mem_image.mpr ⟨r n,he,hr n⟩)
  simp [unmix,Finsupp.notMem_support_iff.mp H.1,Finsupp.notMem_support_iff.mp J]

theorem unmixFinsupp_apply_candidate {d : ℕ} (r : Lattice d → Lattice d)
    (hr : Function.Involutive r) (f : FinSeq d) :
    (unmixFinsuppCandidate r hr f : Seq d) = unmix r f := by
  funext n; exact supported_toFinsupp_apply _ _

noncomputable def tensorPhiInvFinsuppCandidate {d : ℕ} (f : FinSeq d) : FinSeq d :=
  (List.ofFn (fun j : Fin d => j)).reverse.foldl (fun g j => unmixFinsuppCandidate (flip j) (flip_involutive j) g) f

theorem tensorPhiInvFinsupp_apply_candidate {d : ℕ} (f : FinSeq d) :
    (tensorPhiInvFinsuppCandidate f : Seq d) = tensorPhiInv f := by
  unfold tensorPhiInvFinsuppCandidate tensorPhiInv
  generalize (List.ofFn (fun j : Fin d => j)).reverse = l
  induction l generalizing f with
  | nil => rfl
  | cons j l ih => simp only [List.foldl_cons]; rw [ih,unmixFinsupp_apply_candidate]

/-- Each actual finite sequence transform lies in the corresponding physical span. -/
theorem physical_finite_span_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ) (hh : 0 < h)
    (f : FinSeq d) : ∃ G ∈ Submodule.span ℂ (Set.range (physicalKernelVector (d := d) k h hh)),
      (G : PhysicalL2 d h) =ᵐ[freqMeasure d h] physicalSeries k h f := by
  classical
  have h2 := finsupp_seqMem h hh 2 (by norm_num) f
  let G : PhysicalL2 d h := ∑ n ∈ f.support, weightedCoefficients h hh f h2 n • physicalKernelVector k h hh n
  refine ⟨G, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n))
  · have H := physicalPartial_ae_candidate k h hh f.support f h2
    apply H.trans
    apply Filter.Eventually.of_forall
    intro y
    unfold physicalPartial physicalSeries
    congr 1
    symm
    apply tsum_eq_sum
    intro n hn; simp [Finsupp.notMem_support_iff.mp hn]

/-- For each Fourier basis vector, explicitly take the inverse Hartley
reflection of the normalized point mass. Its Hartley transform is that vector. -/
theorem physical_fourier_mem_hartley_span_candidate {d : ℕ} (k : HilbertKernel) (h : ℝ)
    (hh : 0 < h) (n : Lattice d) :
    physicalKernelVector .fourier h hh n ∈ Submodule.span ℂ (Set.range (physicalKernelVector (d := d) k h hh)) := by
  classical
  let c : ℂ := ((Real.sqrt (h^d) : ℂ))⁻¹
  let f : FinSeq d := Finsupp.single n c
  let g : FinSeq d := match k with
    | .fourier => f
    | .joint => unmixFinsuppCandidate Neg.neg (fun x => neg_neg x) f
    | .separable => tensorPhiInvFinsuppCandidate f
  have g1 := finsupp_seqMem h hh 1 one_ne_zero g
  have E : physicalSeries k h g = fourier h f := by
    cases k
    · exact physicalSeries_fourier h f
    · rw [physicalSeries_joint, joint_operator_weighted_l1 h hh g g1]
      change fourier h (phi (unmixFinsuppCandidate Neg.neg (fun x => neg_neg x) f)) = _
      rw [unmixFinsupp_apply_candidate]
      exact congrArg (fourier h) (phi_inverse' f)
    · rw [physicalSeries_sep, sep_operator_l1 h g (seqMem_one_summable h hh g g1)]
      change fourier h (tensorPhi (tensorPhiInvFinsuppCandidate f)) = _
      rw [tensorPhiInvFinsupp_apply_candidate, tensor_inverse']
  obtain ⟨G,hG,hGa⟩ := physical_finite_span_candidate k h hh g
  have J : G = physicalKernelVector .fourier h hh n := by
    apply Lp.ext
    filter_upwards [hGa, physicalKernelVector_ae .fourier h hh n] with y hy hz
    rw [hy, hz, E, fourier, tsum_eq_single n]
    · simp only [f, Finsupp.single_eq_same]
      change (h : ℂ)^d * (c * fourierKernel (phase h n y)) =
        (Real.sqrt (h^d) : ℂ) * fourierKernel (phase 1 n (physicalDilation h y))
      have hphase : phase h n y = phase 1 n (physicalDilation h y) :=
        phase_physical_scale h n y
      rw [hphase]
      have hs : (Real.sqrt (h^d) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (pow_pos hh d)).ne'
      have hsq : (Real.sqrt (h^d) : ℂ)^2 = (h : ℂ)^d := by
        exact_mod_cast Real.sq_sqrt (pow_nonneg hh.le d)
      rw [← hsq]
      dsimp only [c]
      calc
        _ = (Real.sqrt (h^d) : ℂ) *
            ((Real.sqrt (h^d) : ℂ) * (Real.sqrt (h^d) : ℂ)⁻¹) *
              fourierKernel (phase 1 n (physicalDilation h y)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hs, mul_one]
    · intro m hm; simp [f,hm]
  exact J ▸ hG

theorem physical_all_density_candidate (d : ℕ) (k : HilbertKernel) (h : ℝ) (hh : 0 < h) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (physicalKernelVector (d := d) k h hh))).topologicalClosure := by
  apply (physical_fourier_density_candidate d h hh).trans
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨n,rfl⟩
  exact physical_fourier_mem_hartley_span_candidate k h hh n

end

end Hartley
