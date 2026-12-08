import Hartley.HilbertOperators
import Hartley.Extensions.FourierBasicComplete

open scoped BigOperators ENNReal
open MeasureTheory
namespace Hartley

/-- True represents +1, false represents -1. The positive exponential
has coefficient b, in agreement with the negative-phase Fourier convention. -/
def signReal (e : Bool) : ℝ := if e then 1 else -1
noncomputable def signCoeff (e : Bool) : ℂ := if e then b else a
noncomputable def signAction {d : ℕ} (e : Fin d → Bool) (y : Frequency d) : Frequency d :=
  fun j => signReal (e j) * y j
noncomputable def signGamma {d : ℕ} (e : Fin d → Bool) : ℂ := ∏ j, signCoeff (e j)
noncomputable def signAngle {d : ℕ} (e : Fin d → Bool) (θ : Frequency d) : ℝ :=
  ∑ j, signReal (e j) * (θ j - Real.pi/4)

theorem sign_coeff_exponential_candidate (e : Bool) :
    signCoeff e = ((Real.sqrt 2)⁻¹ : ℂ) * fourierKernel (signReal e * (Real.pi/4)) := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  cases e <;> apply Complex.ext <;>
    simp [signCoeff,signReal,a,b,fourierKernel,Complex.exp_re,Complex.exp_im,
      Complex.mul_re,Complex.mul_im,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_four,Real.sin_pi_div_four] <;>
    field_simp [hs] <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem sign_gamma_exponential_candidate {d : ℕ} (e : Fin d → Bool) :
    signGamma e = ((Real.sqrt 2)⁻¹ : ℂ)^d *
      fourierKernel ((Real.pi/4) * ∑ j, signReal (e j)) := by
  unfold signGamma
  simp_rw [sign_coeff_exponential_candidate]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← fourierKernel_finset_sum]
  congr 1
  rw [Finset.mul_sum]
  apply congrArg fourierKernel
  apply Finset.sum_congr rfl
  intro j _; ring

theorem signed_kernel_expansion_candidate {d : ℕ} (θ : Frequency d) :
    (∏ j, (cas (θ j) : ℂ)) = ∑ e : Fin d → Bool,
      signGamma e * fourierKernel (-(∑ j, signReal (e j) * θ j)) := by
  classical
  have E (j : Fin d) : (cas (θ j) : ℂ) = ∑ e : Bool,
      signCoeff e * fourierKernel (-(signReal e * θ j)) := by
    rw [cas_fourier_kernel]
    simp [Fintype.sum_bool,signCoeff,signReal] <;> ring
  simp_rw [E]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.prod_mul_distrib,← fourierKernel_finset_sum,Finset.sum_neg_distrib]
  rfl

theorem signed_kernel_term_candidate {d : ℕ} (θ : Frequency d) (e : Fin d → Bool) :
    signGamma e * fourierKernel (-(∑ j, signReal (e j)*θ j)) =
      ((Real.sqrt 2)⁻¹ : ℂ)^d * fourierKernel (-signAngle e θ) := by
  rw [sign_gamma_exponential_candidate,mul_assoc,← fourierKernel_add]
  congr 2
  unfold signAngle
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,Finset.mul_sum]
  have E : (∑ j, Real.pi/4 * signReal (e j)) = ∑ j, signReal (e j) * (Real.pi/4) := by
    apply Finset.sum_congr rfl; intro j _; ring
  rw [E]; ring

/-- Pair sign vectors by their first coordinate. The two summands are
conjugates because the phase changes sign under simultaneous negation. -/
def signHeadEquiv (d : ℕ) : Bool × (Fin d → Bool) ≃ (Fin (d+1) → Bool) where
  toFun x := Fin.cons x.1 x.2
  invFun e := (e 0,Fin.tail e)
  left_inv x := by cases x; simp
  right_inv e := by funext j; refine Fin.cases ?_ (fun k => ?_) j <;> rfl

def signOppositeEquiv (d : ℕ) : (Fin d → Bool) ≃ (Fin d → Bool) where
  toFun e := fun j => !e j
  invFun e := fun j => !e j
  left_inv e := by funext j; simp
  right_inv e := by funext j; simp

theorem sign_angle_opposite_candidate {d : ℕ} (e : Fin d → Bool) (θ : Frequency d) :
    signAngle (fun j => !e j) θ = -signAngle e θ := by
  unfold signAngle
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _; cases he : e j <;> simp [he, signReal]

theorem paired_kernel_expansion_candidate {d : ℕ} (θ : Frequency (d+1)) :
    (∏ j, cas (θ j)) = 2 * ((Real.sqrt 2)⁻¹)^(d+1) *
      ∑ e : Fin d → Bool, Real.cos (signAngle (Fin.cons true e) θ) := by
  classical
  have H := signed_kernel_expansion_candidate θ
  simp_rw [signed_kernel_term_candidate] at H
  rw [← Finset.mul_sum,← (signHeadEquiv d).sum_comp] at H
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at H
  change (∏ j, (cas (θ j) : ℂ)) = ((Real.sqrt 2)⁻¹ : ℂ)^(d+1) *
    ((∑ e : Fin d → Bool, fourierKernel (-signAngle (Fin.cons true e) θ)) +
      ∑ e : Fin d → Bool, fourierKernel (-signAngle (Fin.cons false e) θ)) at H
  have E : (∑ e : Fin d → Bool, fourierKernel (-signAngle (Fin.cons false e) θ)) =
      ∑ e : Fin d → Bool, fourierKernel (signAngle (Fin.cons true e) θ) := by
    rw [← (signOppositeEquiv d).sum_comp]
    apply Finset.sum_congr rfl
    intro e _
    have J : (Fin.cons false (fun j => !e j) : Fin (d+1) → Bool) =
        fun j => !((Fin.cons true e : Fin (d+1) → Bool) j) := by
      funext j; refine Fin.cases ?_ (fun k => ?_) j <;> rfl
    change fourierKernel (-signAngle (Fin.cons false (fun j => !e j)) θ) = _
    rw [J,sign_angle_opposite_candidate,neg_neg]
  rw [E,← Finset.sum_add_distrib] at H
  have J (t : ℝ) : fourierKernel (-t) + fourierKernel t = (2*Real.cos t : ℝ) := by
    apply Complex.ext <;>
      simp [fourierKernel, Complex.exp_re, Complex.exp_im, Real.cos_neg, Real.sin_neg,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring
  simp_rw [J] at H
  -- Transport the equality to ℝ before rearranging the scalar factors.
  have K : (∏ j, cas (θ j)) = ((Real.sqrt 2)⁻¹)^(d+1) *
      ∑ e : Fin d → Bool, 2 * Real.cos (signAngle (Fin.cons true e) θ) := by
    first
    | exact_mod_cast H
    | simp only [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_sum,
        ← Complex.ofReal_prod, ← Complex.ofReal_mul] at H
      simpa only [Complex.ofReal_re] using congrArg Complex.re H
  rw [← Finset.mul_sum] at K
  calc
    _ = ((Real.sqrt 2)⁻¹)^(d+1) *
        (2 * ∑ e : Fin d → Bool, Real.cos (signAngle (Fin.cons true e) θ)) := K
    _ = _ := by ring

theorem tsum_finite_sign_exchange_candidate {X J : Type*} (s : Finset J) (A : J → X → ℂ)
    (H : ∀ j ∈ s, Summable (A j)) :
    (∑' x, ∑ j ∈ s, A j x) = ∑ j ∈ s, ∑' x, A j x := by
  classical
  -- A finite induction avoids relying on a version-specific exchange lemma.
  have S (t : Finset J) (ht : ∀ j ∈ t, Summable (A j)) :
      Summable (fun x => ∑ j ∈ t, A j x) ∧
        (∑' x, ∑ j ∈ t, A j x) = ∑ j ∈ t, ∑' x, A j x := by
    induction t using Finset.induction_on with
    | empty =>
      simp
      exact summable_zero
    | @insert j t hj ih =>
      have hA := ht j (Finset.mem_insert_self j t)
      have hT := ih (fun k hk => ht k (Finset.mem_insert_of_mem hk))
      simp only [Finset.sum_insert hj]
      refine ⟨hA.add hT.1, ?_⟩
      rw [hA.tsum_add hT.1, hT.2]
  exact (S s H).2

theorem sep_signed_fourier_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) (y : Frequency d) :
    sepHartley h f y = ∑ e : Fin d → Bool, signGamma e * fourier h f (-signAction e y) := by
  classical
  have hs := seqMem_one_summable h hh f hf
  have H (n : Lattice d) (e : Fin d → Bool) :
      phase h n (-signAction e y) = -(∑ j, signReal (e j) * (h*(n j : ℝ)*y j)) := by
    unfold phase signAction
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _; simp only [Pi.neg_apply]; ring
  unfold sepHartley fourier
  have K (n : Lattice d) : (∏ j, (cas (h*(n j : ℝ)*y j) : ℂ)) =
      ∑ e : Fin d → Bool, signGamma e * fourierKernel (phase h n (-signAction e y)) := by
    rw [signed_kernel_expansion_candidate]
    apply Finset.sum_congr rfl
    intro e _; rw [H]
  simp_rw [K,Finset.mul_sum]
  have S (e : Fin d → Bool) : Summable (fun n : Lattice d =>
      f n * (signGamma e * fourierKernel (phase h n (-signAction e y)))) := by
    have J := (fourier_absolute h f hs (-signAction e y)).of_norm.mul_left (signGamma e)
    simpa only [mul_left_comm] using J
  rw [tsum_finite_sign_exchange_candidate _ _ (fun e _ => S e),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp_rw [mul_left_comm (f _) (signGamma e),tsum_mul_left]
  ring

/-- Real-valued coefficients give the conjugate symmetry used in the real
conversion formula. -/
theorem fourier_real_conjugate_candidate {d : ℕ} (h : ℝ) (f : Seq d)
    (hf : ∀ n, (f n).im = 0) (y : Frequency d) :
    fourier h f (-y) = (starRingEnd ℂ) (fourier h f y) := by
  have R (n : Lattice d) : (starRingEnd ℂ) (f n) = f n := by
    apply Complex.ext <;> simp [hf n]
  unfold fourier
  rw [map_mul,map_pow]
  simp only [Complex.conj_ofReal]
  congr 1
  change (∑' n : Lattice d, f n * fourierKernel (phase h n (-y))) =
    star (∑' n : Lattice d, f n * fourierKernel (phase h n y))
  rw [tsum_star]
  apply tsum_congr
  intro n
  change f n * fourierKernel (phase h n (-y)) =
    (starRingEnd ℂ) (f n * fourierKernel (phase h n y))
  rw [map_mul,R,phase_neg_frequency,fourier_kernel_conjugate]

/-- Real-data conversion, pairing every negative-head sign with its opposite. -/
theorem sep_signed_real_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq (d+1))
    (hf : SeqMem h 1 f) (hr : ∀ n, (f n).im = 0) (y : Frequency (d+1)) :
    sepHartley h f y = (2 * ∑ e : Fin d → Bool,
      ((starRingEnd ℂ) (signGamma (Fin.cons true e)) * fourier h f (signAction (Fin.cons true e) y)).re : ℝ) := by
  classical
  have H := sep_signed_fourier_candidate h hh f hf y
  rw [← (signHeadEquiv d).sum_comp,Fintype.sum_prod_type,Fintype.sum_bool] at H
  change sepHartley h f y =
    (∑ e : Fin d → Bool, signGamma (Fin.cons true e) * fourier h f (-signAction (Fin.cons true e) y)) +
    (∑ e : Fin d → Bool, signGamma (Fin.cons false e) * fourier h f (-signAction (Fin.cons false e) y)) at H
  have C (e : Fin (d+1) → Bool) : signGamma (fun j => !e j) = (starRingEnd ℂ) (signGamma e) := by
    unfold signGamma
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j _; cases he : e j <;> apply Complex.ext <;> norm_num [he,signCoeff,a,b]
  have Y (e : Fin (d+1) → Bool) : signAction (fun j => !e j) y = -signAction e y := by
    funext j; cases he : e j <;> simp [he,signAction,signReal]
  have E : (∑ e : Fin d → Bool, signGamma (Fin.cons false e) * fourier h f (-signAction (Fin.cons false e) y)) =
      ∑ e : Fin d → Bool, (starRingEnd ℂ) (signGamma (Fin.cons true e)) * fourier h f (signAction (Fin.cons true e) y) := by
    rw [← (signOppositeEquiv d).sum_comp]
    apply Finset.sum_congr rfl
    intro e _
    have J : (Fin.cons false (fun j => !e j) : Fin (d+1) → Bool) =
        fun j => !((Fin.cons true e : Fin (d+1) → Bool) j) := by
      funext j; refine Fin.cases ?_ (fun k => ?_) j <;> rfl
    change signGamma (Fin.cons false (fun j => !e j)) *
      fourier h f (-signAction (Fin.cons false (fun j => !e j)) y) = _
    rw [J,C,Y,neg_neg]
  rw [E,← Finset.sum_add_distrib] at H
  rw [H,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [fourier_real_conjugate_candidate h f hr]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

/-- Conversion operator on all weighted domains. -/
noncomputable def convertHartley {d : ℕ} (f : Seq d) : Seq d := phiInv (tensorPhi f)

theorem conversion_norm_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞)
    (hp : 1 ≤ p) (f : Seq d) (hf : SeqMem h p f) :
    SeqMem h p (convertHartley f) ∧ seqNorm h p (convertHartley f) ≤
      (reflectionBound p)^(d+1) * seqNorm h p f := by
  have hp0 := ne_of_gt (zero_lt_one.trans_le hp)
  have ht := (reflection_mem_all_candidate h hh p hp0 f hf).2.2.1
  refine ⟨(reflection_mem_all_candidate h hh p hp0 (tensorPhi f) ht).2.1,?_⟩
  calc
    _ ≤ reflectionBound p * seqNorm h p (tensorPhi f) := (reflection_upper_all_candidate h hh p hp0 (tensorPhi f)).2.1
    _ ≤ reflectionBound p * ((reflectionBound p)^d * seqNorm h p f) :=
      mul_le_mul_left' (reflection_upper_all_candidate h hh p hp0 f).2.2.1 _
    _ = _ := by rw [pow_succ]; ac_rfl

theorem conversion_l1_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) (hf : SeqMem h 1 f) :
    sepHartley h f = jointHartley h (convertHartley f) := by
  rw [sep_operator_l1 h f (seqMem_one_summable h hh f hf),
    joint_operator_weighted_l1 h hh _ (conversion_norm_candidate h hh 1 le_rfl f hf).1,
    convertHartley,phi_inverse']

theorem conversion_l2_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) (hf : SeqMem h 2 f) :
    weightedSynthesis .separable h hh f hf = weightedSynthesis .joint h hh (convertHartley f)
      (conversion_norm_candidate h hh 2 (by norm_num) f hf).1 := by
  rw [sep_hilbert_operator_candidate,joint_hilbert_operator_candidate]
  have E : phi (convertHartley f) = tensorPhi f := phi_inverse' (tensorPhi f)
  have transport (u v : Seq d) (hu : SeqMem h 2 u) (hv : SeqMem h 2 v)
      (he : u = v) : weightedSynthesis .fourier h hh u hu =
        weightedSynthesis .fourier h hh v hv := by
    subst v
    rfl
  exact transport _ _ _ _ E.symm

/-- A concrete two-coordinate witness, valid for all positive physical steps. -/
theorem joint_sep_distinct_candidate (d : ℕ) (h : ℝ) (hh : 0 < h) :
    ∃ f : FinSeq (d+2), ∃ y : Frequency (d+2), jointHartley h f y ≠ sepHartley h f y := by
  classical
  let n : Lattice (d+2) := Fin.cons 1 (Fin.cons 1 (fun _ : Fin d => 0))
  let y : Frequency (d+2) := Fin.cons (Real.pi/(2*h)) (Fin.cons (Real.pi/(2*h)) (fun _ : Fin d => 0))
  refine ⟨Finsupp.single n 1,y,?_⟩
  have H : h*(Real.pi/(2*h)) = Real.pi/2 := by field_simp [hh.ne']
  have P : phase h n y = Real.pi := by
    unfold phase; simp [n,y,Fin.sum_univ_succ,mul_add,H] <;> ring
  have Q : (∏ j : Fin (d+2), (cas (h*(n j : ℝ)*y j) : ℂ)) = 1 := by
    have C : cas (h * (Real.pi / (2 * h))) = 1 := by
      rw [H]; simp [cas, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have Z : cas 0 = 1 := by simp [cas]
    simp [n,y,Fin.prod_univ_succ,C,Z]
  unfold jointHartley sepHartley
  rw [tsum_eq_single n,tsum_eq_single n]
  · simp only [Finsupp.single_eq_same,one_mul,P,Q]
    have E : (cas Real.pi : ℂ) = -1 := by simp [cas]
    rw [E]
    intro he
    have hz : (h:ℂ)^(d+2) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hh.ne')
    have J := mul_left_cancel₀ hz he
    norm_num at J
  all_goals intro m hm; simp [Finsupp.single_apply,hm]

theorem convertHartley_not_identity_candidate (d : ℕ) (h : ℝ) (hh : 0 < h) :
    ∃ f : FinSeq (d+2), convertHartley f ≠ (f : Seq (d+2)) := by
  obtain ⟨f,y,H⟩ := joint_sep_distinct_candidate d h hh
  refine ⟨f,?_⟩
  intro E
  have J := congrFun (conversion_l1_candidate h hh f (finsupp_seqMem h hh 1 one_ne_zero f)) y
  rw [E] at J
  exact H J.symm

noncomputable def hilbertConversion {d : ℕ} (h : ℝ) (hh : 0 < h) :
    CoefficientL2 d ≃ₗᵢ[ℂ] CoefficientL2 d :=
  (hilbertReflection .separable h hh).trans (hilbertReflection .joint h hh).symm

theorem hilbertConversion_apply_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 2 f) : hilbertConversion h hh (weightedCoefficients h hh f hf) =
      weightedCoefficients h hh (convertHartley f) (conversion_norm_candidate h hh 2 (by norm_num) f hf).1 := by
  change (hilbertReflection .joint h hh).symm (hilbertReflection .separable h hh (weightedCoefficients h hh f hf)) = _
  rw [hilbertReflection_sep_apply_candidate,hilbertReflection_joint_inverse_candidate]
  rfl

/-- The complete sign conversion target. The coefficient (sqrt 2)^(-d)
is the equivalent expression for 2^(-d/2). -/
def Targets.ConversionAll : Prop :=
  (∀ d : ℕ, ∀ e : Fin d → Bool, signGamma e = ((Real.sqrt 2)⁻¹ : ℂ)^d * fourierKernel ((Real.pi/4)*∑ j, signReal (e j))) ∧
  (∀ d : ℕ, ∀ θ : Frequency d, (∏ j, (cas (θ j) : ℂ)) = ∑ e : Fin d → Bool,
    signGamma e * fourierKernel (-(∑ j, signReal (e j)*θ j))) ∧
  (∀ d : ℕ, ∀ θ : Frequency (d+1), (∏ j, cas (θ j)) = 2*((Real.sqrt 2)⁻¹)^(d+1)*
    ∑ e : Fin d → Bool, Real.cos (signAngle (Fin.cons true e) θ)) ∧
  (∀ (d : ℕ) (h : ℝ), 0 < h → ∀ f : Seq d, SeqMem h 1 f → ∀ y,
    sepHartley h f y = ∑ e : Fin d → Bool, signGamma e * fourier h f (-signAction e y)) ∧
  (∀ (d : ℕ) (h : ℝ), 0 < h → ∀ f : Seq (d+1), SeqMem h 1 f → (∀ n, (f n).im = 0) → ∀ y,
    sepHartley h f y = (2 * ∑ e : Fin d → Bool,
      ((starRingEnd ℂ) (signGamma (Fin.cons true e)) * fourier h f (signAction (Fin.cons true e) y)).re : ℝ)) ∧
  (∀ (d : ℕ) (h : ℝ), 0 < h → ∀ f : Seq d, SeqMem h 1 f → sepHartley h f = jointHartley h (convertHartley f)) ∧
  (∀ (d : ℕ) (h : ℝ) (hh : 0 < h) (f : Seq d) (hf : SeqMem h 2 f),
    ∃ hg : SeqMem h 2 (convertHartley f), weightedSynthesis .separable h hh f hf = weightedSynthesis .joint h hh (convertHartley f) hg ∧
      hilbertConversion h hh (weightedCoefficients h hh f hf) = weightedCoefficients h hh (convertHartley f) hg) ∧
  (∀ (d : ℕ) (h : ℝ) (p : ℝ≥0∞), 0 < h → 1 ≤ p → ∀ f : Seq d, SeqMem h p f →
    SeqMem h p (convertHartley f) ∧ seqNorm h p (convertHartley f) ≤ (reflectionBound p)^(d+1)*seqNorm h p f) ∧
  (∀ (d : ℕ) (h : ℝ), 0 < h → ∃ f : FinSeq (d+2), ∃ y, jointHartley h f y ≠ sepHartley h f y) ∧
  (∀ (d : ℕ) (h : ℝ), 0 < h → ∃ f : FinSeq (d+2), convertHartley f ≠ (f : Seq (d+2)))

theorem conversionAll_candidate : Targets.ConversionAll := by
  refine ⟨fun _ => sign_gamma_exponential_candidate,fun _ => signed_kernel_expansion_candidate,
    fun _ => paired_kernel_expansion_candidate,fun _ => sep_signed_fourier_candidate,
    fun _ => sep_signed_real_candidate,fun _ => conversion_l1_candidate,?_,
    (fun d h p hh hp f hf => conversion_norm_candidate (d:=d) h hh p hp f hf),joint_sep_distinct_candidate,convertHartley_not_identity_candidate⟩
  intro d h hh f hf
  exact ⟨(conversion_norm_candidate h hh 2 (by norm_num) f hf).1,
    conversion_l2_candidate h hh f hf,hilbertConversion_apply_candidate h hh f hf⟩

example : Targets.ConversionAll := conversionAll_candidate
end Hartley
