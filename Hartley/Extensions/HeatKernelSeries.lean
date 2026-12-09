import Hartley.Extensions.LaplacianShift
import Hartley.Extensions.FourierBanach
import Hartley.Extensions.BesselPositive
import Hartley.Extensions.LaplacianBound

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace Hartley

/-! V45: construct the heat kernel in the complete l1 carrier.  This
avoids assuming the Bessel integral identity.  All declarations are source
candidates pending the pinned Lean/Mathlib build. -/

/-- Evaluation of the actual Fourier series is a continuous linear
functional on the normalized complete coefficient space. -/
noncomputable def heatFourierEval {d : ℕ} (h : ℝ) (hh : 0 < h)
    (y : Frequency d) : FourierL1Carrier d →L[ℂ] ℂ :=
  ({ toFun := fun x => fourier h (physicalL1Sequence h x) y
     map_add' := by
       intro x z
       have E : physicalL1Sequence h (x+z) = physicalL1Sequence h x + physicalL1Sequence h z := by
         funext n; simp [physicalL1Sequence,mul_add]
       rw [E,fourier_add_l1_v36_candidate h hh _ _ (physicalL1Sequence_mem_candidate h hh x)
         (physicalL1Sequence_mem_candidate h hh z)]
     map_smul' := by
       intro c x
       have E : physicalL1Sequence h (c • x) = c • physicalL1Sequence h x := by
         funext n; simp [physicalL1Sequence,smul_eq_mul]; ring
       rw [E,fourier_smul_v36_candidate]; rfl } : FourierL1Carrier d →ₗ[ℂ] ℂ).mkContinuous 1 (by
       intro x
       have H := fourier_l1_bound h hh (physicalL1Sequence h x)
         (seqMem_one_summable h hh _ (physicalL1Sequence_mem_candidate h hh x)) y
       have E := physicalL1Sequence_norm_candidate h hh x
       rw [seqNorm_one_real_sum h hh _ (seqMem_one_summable h hh _ (physicalL1Sequence_mem_candidate h hh x))] at E
       have Q := congrArg ENNReal.toReal E
       rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (norm_nonneg _)] at Q
       simpa [Q] using H)

/-- Coordinate evaluation of the physical sequence, also continuous. -/
noncomputable def heatCoordinateEval {d : ℕ} (h : ℝ) (hh : 0 < h)
    (n : Lattice d) : FourierL1Carrier d →L[ℂ] ℂ :=
  ({ toFun := fun x => physicalL1Sequence h x n
     map_add' := by intro x z; simp [physicalL1Sequence,mul_add]
     map_smul' := by intro c x; simp [physicalL1Sequence,smul_eq_mul]; ring } :
       FourierL1Carrier d →ₗ[ℂ] ℂ).mkContinuous (h^d)⁻¹ (by
    intro x
    change ‖((h:ℂ)^d)⁻¹ * x n‖ ≤ (h^d)⁻¹ * ‖x‖
    rw [norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0) x n)

/-- Each normalized point mass is a nonnegative real sequence. -/
theorem delta_nonnegative_v45_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (m : Lattice d) :
    RealNonnegativeSeq (delta h m) := by
  intro n
  by_cases E : n=m
  · subst n; rw [delta,if_pos rfl,← Complex.ofReal_pow,← Complex.ofReal_inv]
    exact ⟨inv_nonneg.mpr (pow_nonneg hh.le d), Complex.ofReal_im _⟩
  · simp [delta,E]

/-- Unnormalized nearest-neighbour jump measure (mass 2d). -/
noncomputable def heatJump {d : ℕ} (h : ℝ) : Seq d :=
  ∑ j : Fin d, (delta h (basisVec j) + delta h (-basisVec j))

theorem heatJump_mem_v45_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) :
    SeqMem h 1 (heatJump (d:=d) h) := by
  unfold heatJump
  exact (fourier_finset_sum_v36_candidate h hh Finset.univ
    (fun j : Fin d => delta h (basisVec j) + delta h (-basisVec j))
    (fun j _ => (delta_shift_mem_candidate h hh _).add (delta_shift_mem_candidate h hh _)) 0).1

theorem heatJump_nonnegative_v45_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) :
    RealNonnegativeSeq (heatJump (d:=d) h) := by
  intro n
  simp only [heatJump,Finset.sum_apply,Pi.add_apply]
  constructor
  · change 0 ≤ Complex.reCLM (∑ j : Fin d, (delta h (basisVec j) n + delta h (-basisVec j) n))
    rw [map_sum]
    change 0 ≤ ∑ j : Fin d, (delta h (basisVec j) n + delta h (-basisVec j) n).re
    simp only [Complex.add_re]
    exact Finset.sum_nonneg (fun j _ => add_nonneg
      (delta_nonnegative_v45_candidate h hh (basisVec j) n).1
      (delta_nonnegative_v45_candidate h hh (-basisVec j) n).1)
  · change Complex.imCLM (∑ j : Fin d, (delta h (basisVec j) n + delta h (-basisVec j) n)) = 0
    rw [map_sum]
    change (∑ j : Fin d, (delta h (basisVec j) n + delta h (-basisVec j) n).im) = 0
    apply Finset.sum_eq_zero
    intro j hj
    rw [Complex.add_im,(delta_nonnegative_v45_candidate h hh (basisVec j) n).2,
      (delta_nonnegative_v45_candidate h hh (-basisVec j) n).2,add_zero]

/-- Exact characteristic polynomial of the jump measure. -/
theorem heatJump_symbol_v45_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (y : Frequency d) :
    fourier h (heatJump h) y = (2*(d:ℝ)-h^2*omega h y : ℝ) := by
  unfold heatJump
  rw [(fourier_finset_sum_v36_candidate h hh Finset.univ
    (fun j : Fin d => delta h (basisVec j) + delta h (-basisVec j))
    (fun j _ => (delta_shift_mem_candidate h hh _).add (delta_shift_mem_candidate h hh _)) y).2]
  have E (j : Fin d) : fourier h (delta h (basisVec j)+delta h (-basisVec j)) y =
      ((2-4*Real.sin (h*y j/2)^2 : ℝ):ℂ) := by
    rw [fourier_add_l1_v36_candidate h hh _ _ (delta_shift_mem_candidate h hh _)
      (delta_shift_mem_candidate h hh _),fourier_delta_shift_candidate h hh,
      fourier_delta_shift_candidate h hh,phase_neg_lattice,basis_phase_candidate]
    have H := laplace_character_pair_candidate (h*y j)
    calc
      _ = (fourierKernel (h*y j) + fourierKernel (-(h*y j)) - 2) + 2 := by ring
      _ = _ := by rw [H]; push_cast; ring
  simp_rw [E]
  unfold omega
  push_cast
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hc : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp [hc]

/-- The positive jump measure has exactly its total mass as its l1 norm. -/
theorem heatJump_norm_v45_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) :
    seqNorm h 1 (heatJump (d:=d) h) = ENNReal.ofReal (2*(d:ℝ)) := by
  have hm := heatJump_mem_v45_candidate (d:=d) h hh
  have H := positive_mass_norm_candidate h hh _ hm (heatJump_nonnegative_v45_candidate h hh)
  rw [← fourier_zero_mass,heatJump_symbol_v45_candidate h hh] at H
  have E : omega h (0 : Frequency d) = 0 := by simp [omega]
  rw [E,mul_zero,sub_zero] at H
  have J := congrArg Complex.re H
  change 2*(d:ℝ) = (seqNorm h 1 (heatJump (d:=d) h)).toReal at J
  calc
    seqNorm h 1 (heatJump (d:=d) h) = ENNReal.ofReal (seqNorm h 1 (heatJump (d:=d) h)).toReal :=
      (ENNReal.ofReal_toReal hm.2.ne).symm
    _ = ENNReal.ofReal (2*(d:ℝ)) := congrArg ENNReal.ofReal J.symm

/-- Convolution powers formed in the complete, actual normalized carrier. -/
noncomputable def heatJumpPower {d : ℕ} (h : ℝ) (hh : 0 < h) : ℕ → FourierL1Carrier d
  | 0 => physicalL1Unit h hh
  | n+1 => physicalL1Product h hh
      (physicalL1Coefficients h hh (heatJump h) (heatJump_mem_v45_candidate h hh))
      (heatJumpPower h hh n)

theorem heatJumpPower_norm_v45_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (n : ℕ) :
    ‖heatJumpPower (d:=d) h hh n‖ ≤ (2*(d:ℝ))^n := by
  have J : ‖physicalL1Coefficients h hh (heatJump (d:=d) h) (heatJump_mem_v45_candidate h hh)‖ = 2*(d:ℝ) := by
    have H := physicalL1_norm_candidate h hh _ (heatJump_mem_v45_candidate (d:=d) h hh)
    rw [heatJump_norm_v45_candidate h hh] at H
    have E := congrArg ENNReal.toReal H
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*(d:ℝ))] using E
  induction n with
  | zero =>
    have H := physicalL1_norm_candidate h hh (delta h (0:Lattice d)) (delta_mem_one h hh)
    rw [delta_norm_one_candidate h hh] at H
    have E := congrArg ENNReal.toReal H
    simpa [heatJumpPower,physicalL1Unit,ENNReal.toReal_ofReal (norm_nonneg _)] using E.le
  | succ n ih =>
    rw [heatJumpPower,pow_succ']
    exact (physicalL1Product_norm_candidate h hh _ _).trans (by rw [J]; exact mul_le_mul_of_nonneg_left ih (by positivity))

theorem heatJumpPower_symbol_v45_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (n : ℕ) (y : Frequency d) :
    heatFourierEval h hh y (heatJumpPower h hh n) = ((2*(d:ℝ)-h^2*omega h y : ℝ):ℂ)^n := by
  induction n with
  | zero =>
    change fourier h (physicalL1Sequence h (physicalL1Unit h hh)) y = _
    rw [physicalL1Unit,physicalL1_left_candidate,fourier_delta_zero_candidate h hh]
    simp
  | succ n ih =>
    change fourier h (physicalL1Sequence h (physicalL1Product h hh
      (physicalL1Coefficients h hh (heatJump h) (heatJump_mem_v45_candidate h hh))
      (heatJumpPower h hh n))) y = _
    rw [physicalL1Product_sequence_candidate h hh,fourier_convolution_factorization h hh _ _
      (physicalL1Sequence_mem_candidate h hh _) (physicalL1Sequence_mem_candidate h hh _),
      physicalL1_left_candidate h hh,heatJump_symbol_v45_candidate h hh]
    change _ * heatFourierEval h hh y (heatJumpPower h hh n) = _
    rw [ih,pow_succ' ((2*(d:ℝ)-h^2*omega h y : ℝ):ℂ) n]

theorem heatJumpPower_nonnegative_v45_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (n : ℕ) :
    RealNonnegativeSeq (physicalL1Sequence h (heatJumpPower (d:=d) h hh n)) := by
  induction n with
  | zero =>
    rw [heatJumpPower,physicalL1Unit,physicalL1_left_candidate]
    exact delta_nonnegative_v45_candidate h hh 0
  | succ n ih =>
    rw [heatJumpPower,physicalL1Product_sequence_candidate,physicalL1_left_candidate]
    exact convF_nonnegative_candidate h hh _ _ (heatJump_nonnegative_v45_candidate h hh) ih

/-- The unscaled exponential series has absolute convergence in the actual
Banach space, rather than merely pointwise convergence of scalar series. -/
noncomputable def heatSeriesTerm {d : ℕ} (h t : ℝ) (hh : 0 < h) (n : ℕ) : FourierL1Carrier d :=
  (((t/h^2)^n / (Nat.factorial n:ℝ) : ℝ):ℂ) • heatJumpPower h hh n

theorem heatSeries_summable_v45_candidate {d : ℕ} (h t : ℝ) (hh : 0 < h) (ht : 0 ≤ t) :
    Summable (heatSeriesTerm (d:=d) h t hh) := by
  have H : Summable (fun n : ℕ => (t/h^2*(2*(d:ℝ)))^n/(Nat.factorial n:ℝ)) := by
    exact Real.summable_pow_div_factorial _
  refine H.of_norm_bounded ?_
  intro n
  rw [heatSeriesTerm,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow]
  calc
    _ ≤ ((t/h^2)^n/(Nat.factorial n:ℝ))*(2*(d:ℝ))^n :=
      mul_le_mul_of_nonneg_left (heatJumpPower_norm_v45_candidate h hh n) (by positivity)
    _ = _ := by ring

noncomputable def heatSeriesCarrier {d : ℕ} (h t : ℝ) (hh : 0 < h) : FourierL1Carrier d :=
  (Real.exp (-(2*(d:ℝ)*t/h^2)) : ℂ) • ∑' n : ℕ, heatSeriesTerm h t hh n

/-- The actual Fourier series of the Poisson jump construction is exactly
 the multiplier used by the manuscript. -/
theorem heatSeries_symbol_v45_candidate {d : ℕ} (h t : ℝ) (hh : 0 < h) (ht : 0 ≤ t) :
    fourier h (physicalL1Sequence h (heatSeriesCarrier (d:=d) h t hh)) = heatSymbol h t := by
  funext y
  change heatFourierEval h hh y (heatSeriesCarrier h t hh) = _
  unfold heatSeriesCarrier
  rw [map_smul]
  have H := (heatSeries_summable_v45_candidate (d:=d) h t hh ht).hasSum.mapL (heatFourierEval h hh y)
  rw [← H.tsum_eq]
  simp only [heatSeriesTerm,map_smul,smul_eq_mul,heatJumpPower_symbol_v45_candidate]
  let a : ℝ := t/h^2*(2*(d:ℝ)-h^2*omega h y)
  have E : (fun n : ℕ => (((t/h^2)^n / (Nat.factorial n:ℝ) : ℝ):ℂ)*
      ((2*(d:ℝ)-h^2*omega h y : ℝ):ℂ)^n) = fun n => ((a^n/(Nat.factorial n:ℝ):ℝ):ℂ) := by
    funext n
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul]
    congr 1; unfold a; rw [mul_pow]; ring
  rw [E]
  have T : (∑' n : ℕ, ((a^n/(Nat.factorial n:ℝ):ℝ):ℂ)) = (Real.exp a:ℂ) := by
    calc
      _ = ∑' n : ℕ, (a:ℂ)^n/(Nat.factorial n:ℂ) := by
        apply tsum_congr
        intro n
        simp only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
      _ = Complex.exp (a:ℂ) := by
        rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
      _ = (Real.exp a:ℂ) := (Complex.ofReal_exp a).symm
  rw [T,← Complex.ofReal_mul,← Real.exp_add]
  unfold heatSymbol
  have Q : -(2*(d:ℝ)*t/h^2)+a = -t*omega h y := by
    dsimp [a]
    field_simp [hh.ne']
    ring
  rw [Q]

/-- The constructed positive series agrees with the actual inverse-Fourier
heat kernel. At zero time use the manuscript's separate delta convention. -/
theorem heatKernel_mem_symbol_v45_candidate {d : ℕ} (h t : ℝ) (hh : 0 < h) (ht : 0 ≤ t) :
    SeqMem h 1 (heatKernel (d:=d) h t) ∧ fourier h (heatKernel (d:=d) h t) = heatSymbol h t := by
  by_cases E : t=0
  · subst t; rw [heatKernel,if_pos rfl]
    exact ⟨delta_mem_one h hh,by rw [fourier_delta_zero_candidate h hh]; funext y; simp [heatSymbol]⟩
  · let f := physicalL1Sequence h (heatSeriesCarrier (d:=d) h t hh)
    have hf := physicalL1Sequence_mem_candidate h hh (heatSeriesCarrier (d:=d) h t hh)
    have F : fourier h f = heatSymbol h t := heatSeries_symbol_v45_candidate h t hh ht
    have K : heatKernel (d:=d) h t = f := by
      rw [heatKernel,if_neg E,← F,inverseFourier_absolute_candidate h hh f hf]
    rw [K]
    exact ⟨hf,F⟩

set_option maxHeartbeats 1000000 in
/-- Nonnegativity follows from the positive jump powers and continuous
coordinate evaluation of the Banach-space series. -/
theorem heatKernel_nonnegative_v45_candidate {d : ℕ} (h t : ℝ) (hh : 0 < h) (ht : 0 ≤ t) :
    RealNonnegativeSeq (heatKernel (d:=d) h t) := by
  by_cases E : t=0
  · subst t; rw [heatKernel,if_pos rfl]; exact delta_nonnegative_v45_candidate h hh 0
  · let f := physicalL1Sequence h (heatSeriesCarrier (d:=d) h t hh)
    have hf := physicalL1Sequence_mem_candidate h hh (heatSeriesCarrier (d:=d) h t hh)
    have F : fourier h f = heatSymbol h t := heatSeries_symbol_v45_candidate h t hh ht
    have K : heatKernel (d:=d) h t = f := by rw [heatKernel,if_neg E,← F,inverseFourier_absolute_candidate h hh f hf]
    rw [K]
    intro n
    change 0 ≤ (heatCoordinateEval h hh n (heatSeriesCarrier h t hh)).re ∧
      (heatCoordinateEval h hh n (heatSeriesCarrier h t hh)).im = 0
    have H := (heatSeries_summable_v45_candidate (d:=d) h t hh ht).hasSum.mapL (heatCoordinateEval h hh n)
    unfold heatSeriesCarrier
    rw [map_smul,← H.tsum_eq]
    let a : ℕ → ℝ := fun k => ((t/h^2)^k/(Nat.factorial k:ℝ)) *
      (physicalL1Sequence h (heatJumpPower h hh k) n).re
    have A (k : ℕ) : heatCoordinateEval h hh n (heatSeriesTerm (d:=d) h t hh k) = (a k:ℂ) := by
      rw [heatSeriesTerm,map_smul]
      change (((t/h^2)^k/(Nat.factorial k:ℝ):ℝ):ℂ) *
        physicalL1Sequence h (heatJumpPower h hh k) n = (a k:ℂ)
      dsimp only [a]
      rw [Complex.ofReal_mul,realNonnegative_cast_candidate _ (heatJumpPower_nonnegative_v45_candidate h hh k)]
    have T : (∑' k, heatCoordinateEval h hh n (heatSeriesTerm (d:=d) h t hh k)) =
        ((∑' k, a k : ℝ):ℂ) := by
      calc
        _ = ∑' k, (a k:ℂ) := tsum_congr A
        _ = _ := (Complex.ofReal_tsum a).symm
    have B : 0 ≤ ∑' k, a k := tsum_nonneg (fun k =>
      mul_nonneg (by positivity) (heatJumpPower_nonnegative_v45_candidate h hh k n).1)
    rw [T]
    change 0 ≤ ((Real.exp (-(2*(d:ℝ)*t/h^2)):ℂ) * ((∑' k, a k : ℝ):ℂ)).re ∧
      ((Real.exp (-(2*(d:ℝ)*t/h^2)):ℂ) * ((∑' k, a k : ℝ):ℂ)).im = 0
    rw [← Complex.ofReal_mul]
    exact ⟨mul_nonneg (Real.exp_pos _).le B, Complex.ofReal_im _⟩

/-- Unit mass on the actual weighted l1 space. -/
theorem heatKernel_norm_v45_candidate {d : ℕ} (h t : ℝ) (hh : 0 < h) (ht : 0 ≤ t) :
    seqNorm h 1 (heatKernel (d:=d) h t) = 1 := by
  obtain ⟨hm,F⟩ := heatKernel_mem_symbol_v45_candidate (d:=d) h t hh ht
  have H := positive_mass_norm_candidate h hh _ hm (heatKernel_nonnegative_v45_candidate h t hh ht)
  rw [← fourier_zero_mass,F] at H
  have E : heatSymbol h t (0:Frequency d) = 1 := by simp [heatSymbol,omega]
  rw [E] at H
  have J := congrArg Complex.re H
  change (1:ℝ) = (seqNorm h 1 (heatKernel (d:=d) h t)).toReal at J
  calc
    seqNorm h 1 (heatKernel (d:=d) h t) = ENNReal.ofReal (seqNorm h 1 (heatKernel (d:=d) h t)).toReal :=
      (ENNReal.ofReal_toReal hm.2.ne).symm
    _ = ENNReal.ofReal 1 := congrArg ENNReal.ofReal J.symm
    _ = 1 := ENNReal.ofReal_one

/-- Evenness follows from injectivity of the genuine l1 Fourier transform. -/
theorem heatKernel_even_v45_candidate {d : ℕ} (h t : ℝ) (hh : 0 < h) (ht : 0 ≤ t) :
    reflect (heatKernel (d:=d) h t) = heatKernel h t := by
  obtain ⟨hm,F⟩ := heatKernel_mem_symbol_v45_candidate (d:=d) h t hh ht
  apply fourier_absolute_injective_candidate h hh _ _ (seqMem_reflect h hh 1 one_ne_zero _ hm) hm
  funext y
  rw [fourier_reflect,F,heat_symbol_even]

/-- The full originally declared heat semigroup target, with no kernel
properties as premises. -/
theorem heatSemigroup_v45_candidate : Targets.HeatSemigroup := by
  intro d h s t hh hs ht
  obtain ⟨ms,Fs⟩ := heatKernel_mem_symbol_v45_candidate (d:=d) h s hh hs
  obtain ⟨mt,Ft⟩ := heatKernel_mem_symbol_v45_candidate (d:=d) h t hh ht
  obtain ⟨mst,Fst⟩ := heatKernel_mem_symbol_v45_candidate (d:=d) h (s+t) hh (add_nonneg hs ht)
  exact heat_semigroup_from_transform_candidate h s t hh ms mt mst Fs Ft Fst

/-- The full originally declared heat contraction target, including infinity. -/
theorem heatContraction_v45_candidate : Targets.HeatContraction := by
  intro d h κ t p f hh hk ht hp hf
  have ht' := mul_nonneg hk.le ht
  have hm := (heatKernel_mem_symbol_v45_candidate (d:=d) h (κ*t) hh ht').1
  have H := fourier_young_bound h hh 1 p p (by simp [Targets.YoungAdmissible,hp]) _ f hm hf
  rw [heatKernel_norm_v45_candidate h (κ*t) hh ht',one_mul] at H
  exact ⟨⟨(measurable_of_countable _).aestronglyMeasurable,H.trans_lt hf.2⟩,H⟩

end Hartley
