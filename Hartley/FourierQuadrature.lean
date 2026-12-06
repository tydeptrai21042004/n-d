import Hartley.InterpolationMatrix
import Mathlib.Algebra.Ring.GeomSum

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
namespace Hartley

/-- Equally weighted torus samples. No finite-grid replacement of the target
continuous frequency measure is made: exact character quadrature is the bridge. -/
noncomputable def gridSample (m : ℕ) {d : ℕ} (k : Fin d → Fin m) : Frequency d :=
  fun j => 2*Real.pi*(k j).val/m

noncomputable def gridAverage (m : ℕ) {d : ℕ} (F : Frequency d → ℂ) : ℂ :=
  ((m:ℂ)^d)⁻¹ * ∑ k : Fin d → Fin m, F (gridSample m k)

theorem kernel_nat_mul_candidate (x : ℝ) (n : ℕ) :
    fourierKernel ((n:ℝ)*x) = fourierKernel x ^ n := by
  induction n with
  | zero => simp [fourierKernel]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,fourierKernel_add,ih,pow_succ]

/-- Nontrivial roots for every nonzero integer frequency of magnitude < m. -/
theorem quadrature_root_ne_one_candidate (n : ℤ) (m : ℕ) (hm : 0 < m)
    (hn : n≠0) (hsmall : |(n:ℝ)| < m) :
    fourierKernel (2*Real.pi*(n:ℝ)/m) ≠ 1 := by
  intro E
  unfold fourierKernel at E
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp E
  have H := congrArg Complex.im hk
  simp [Complex.mul_im,Complex.mul_re] at H
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have E' : (n:ℝ) = -(k:ℝ)*m := by
    field_simp [hmR.ne'] at H
    calc
      (n:ℝ) = -((m:ℝ)*(k:ℝ)) := by linarith [H]
      _ = -(k:ℝ)*m := by ring
  have hk0 : k ≠ 0 := by intro h; subst k; simp at E'; exact hn (by exact_mod_cast E')
  have hk1 : (1:ℝ) ≤ |(k:ℝ)| := by
    have hsign : k ≤ -1 ∨ 1 ≤ k := by omega
    rcases hsign with hneg | hpos
    · have Hneg : (k:ℝ) ≤ -1 := by exact_mod_cast hneg
      rw [abs_of_nonpos (by linarith : (k:ℝ) ≤ 0)]
      linarith
    · have Hpos : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hpos
      rwa [abs_of_nonneg (by linarith : 0 ≤ (k:ℝ))]
  rw [E',abs_mul,abs_neg,abs_of_pos hmR] at hsmall
  nlinarith [mul_le_mul_of_nonneg_right hk1 hmR.le]

theorem quadrature_circle_sum_candidate (n : ℤ) (m : ℕ) (hm : 0 < m)
    (hsmall : |(n:ℝ)| < m) :
    (∑ k : Fin m, fourierKernel ((n:ℝ)*(2*Real.pi*k.val/m))) = if n=0 then (m:ℂ) else 0 := by
  by_cases hn : n=0
  · subst n; simp [fourierKernel]
  · let r := fourierKernel (2*Real.pi*(n:ℝ)/m)
    have hr : r ≠ 1 := quadrature_root_ne_one_candidate n m hm hn hsmall
    have hpow : r^m=1 := by
      change fourierKernel (2*Real.pi*(n:ℝ)/m)^m = 1
      rw [← kernel_nat_mul_candidate]
      have H : (m:ℝ)*(2*Real.pi*(n:ℝ)/m) = 0+(n:ℝ)*(2*Real.pi) := by
        field_simp [show (m:ℝ) ≠ 0 by exact_mod_cast hm.ne']; ring
      rw [H,fourierKernel_period_shift]
      simp [fourierKernel]
    rw [if_neg hn]
    have E (k : Fin m) : fourierKernel ((n:ℝ)*(2*Real.pi*k.val/m))=r^k.val := by
      change fourierKernel ((n:ℝ)*(2*Real.pi*k.val/m)) =
        fourierKernel (2*Real.pi*(n:ℝ)/m)^k.val
      rw [← kernel_nat_mul_candidate]
      congr 1
      ring
    simp_rw [E]
    rw [Fin.sum_univ_eq_sum_range]
    have H := geom_sum_mul r m
    rw [hpow,sub_self] at H
    exact (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hr)

/-- Exact character quadrature on the product torus. -/
theorem grid_character_candidate {d : ℕ} (n : Lattice d) (m : ℕ) (hm : 0 < m)
    (hs : ∀ j, |(n j:ℝ)| < m) :
    gridAverage m (fun y => fourierKernel (phase 1 n y)) = if n=0 then 1 else 0 := by
  classical
  unfold gridAverage
  simp_rw [character_product,gridSample]
  have P : (∑ k : Fin d → Fin m, ∏ j : Fin d,
      fourierKernel ((n j:ℝ)*(2*Real.pi*(k j).val/m))) =
      ∏ j : Fin d, ∑ a : Fin m, fourierKernel ((n j:ℝ)*(2*Real.pi*a.val/m)) :=
    (Fintype.prod_sum (fun (j : Fin d) (a : Fin m) =>
      fourierKernel ((n j:ℝ)*(2*Real.pi*a.val/m)))).symm
  rw [P]
  have E (j : Fin d) := quadrature_circle_sum_candidate (n j) m hm (hs j)
  simp_rw [E]
  by_cases hn : n=0
  · subst n
    simp [show (m:ℂ) ≠ 0 by exact_mod_cast hm.ne']
  · obtain ⟨j,hj⟩ : ∃ j, n j≠0 := by by_contra! H; exact hn (funext H)
    rw [if_neg hn,Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj),mul_zero]

theorem grid_character_eventual_candidate {d : ℕ} (n : Lattice d) :
    ∀ᶠ m : ℕ in atTop,
      gridAverage m (fun y => fourierKernel (phase 1 n y)) =
      ∫ y, fourierKernel (phase 1 n y) ∂freqMeasure d 1 := by
  let B := 1 + ∑ j : Fin d, (n j).natAbs
  filter_upwards [eventually_ge_atTop B] with m hm
  rw [freq_character_integral,grid_character_candidate n m (by omega)]
  intro j
  have H : (n j).natAbs ≤ ∑ i : Fin d, (n i).natAbs := Finset.single_le_sum (fun i _ => Nat.zero_le ((n i).natAbs)) (Finset.mem_univ j)
  have h : (n j).natAbs < m := by omega
  have hI : ((n j).natAbs : ℤ) < (m : ℤ) := by exact_mod_cast h
  have hAbs : |n j| = ((n j).natAbs : ℤ) := by
    by_cases hj : 0 ≤ n j
    · rw [abs_of_nonneg hj, Int.natAbs_of_nonneg hj]
    · have hj' : 0 ≤ -(n j) := by omega
      have E : ((n j).natAbs : ℤ) = -(n j) := by
        simpa only [Int.natAbs_neg] using (Int.natAbs_of_nonneg hj')
      rw [abs_of_nonpos (by omega : n j ≤ 0), E]
  have hJ : |n j| < (m : ℤ) := by
    rw [hAbs]
    exact hI
  exact_mod_cast hJ

theorem gridAverage_add_candidate {d : ℕ} (m : ℕ) (F G : Frequency d → ℂ) :
    gridAverage m (fun y => F y+G y) = gridAverage m F+gridAverage m G := by
  simp [gridAverage,Finset.sum_add_distrib,mul_add]

theorem gridAverage_const_mul_candidate {d : ℕ} (m : ℕ) (c : ℂ) (F : Frequency d → ℂ) :
    gridAverage m (fun y => c*F y) = c*gridAverage m F := by
  simp [gridAverage,← Finset.mul_sum,mul_left_comm]

/-- Exact eventual equality for every finite character polynomial. -/
theorem grid_poly_eventual_candidate {d : ℕ} {F : Frequency d → ℂ} (hF : CharacterPolynomial d F) :
    ∀ᶠ m : ℕ in atTop, gridAverage m F = ∫ y, F y ∂freqMeasure d 1 := by
  letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  have integ (G : Frequency d → ℂ) (hG : CharacterPolynomial d G) : Integrable G (freqMeasure d 1) := by
    obtain ⟨hc,M,hM⟩ := charPoly_continuous_bounded hG
    exact Integrable.of_bound hc.aestronglyMeasurable M (Eventually.of_forall hM)
  induction hF with
  | zero => simp [gridAverage]
  | term n c =>
    filter_upwards [grid_character_eventual_candidate n] with m hm
    rw [gridAverage_const_mul_candidate,integral_const_mul,hm]
  | add hG hH ihG ihH =>
    filter_upwards [ihG,ihH] with m hm hn
    rw [gridAverage_add_candidate,integral_add (integ _ hG) (integ _ hH),hm,hn]

theorem gridAverage_error_candidate {d : ℕ} (m : ℕ) (hm : 0 < m)
    (F G : Frequency d → ℂ) (ε : ℝ) (_hε : 0 ≤ ε) (h : ∀ y, ‖F y-G y‖≤ε) :
    ‖gridAverage m F-gridAverage m G‖≤ε := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  unfold gridAverage
  rw [← mul_sub,← Finset.sum_sub_distrib,norm_mul,norm_inv,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ ((m:ℝ)^d)⁻¹*(∑ k : Fin d → Fin m, ‖F (gridSample m k)-G (gridSample m k)‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((m:ℝ)^d)⁻¹*(∑ _k : Fin d → Fin m, ε) := by gcongr; exact h _
    _ = ε := by simp; field_simp [hmR.ne']

/-- Continuous integral limit from the same scalar polynomial approximation
used in the earlier compression proof. -/
theorem grid_uniform_limit_candidate {d : ℕ} (F : Frequency d → ℂ) (hc : Continuous F)
    (hF : UniformCharacterApprox F) :
    Tendsto (fun m : ℕ => gridAverage m F) atTop (𝓝 (∫ y, F y ∂freqMeasure d 1)) := by
  letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨G,hG,hclose⟩ := hF (ε/3) (by positivity)
  obtain ⟨hg,M,hM⟩ := charPoly_continuous_bounded hG
  have hfi : Integrable F (freqMeasure d 1) := by
    apply Integrable.of_bound hc.aestronglyMeasurable (M+ε/3)
    exact Eventually.of_forall (fun y => by calc
      ‖F y‖ = ‖F y-G y+G y‖ := by rw [sub_add_cancel]
      _ ≤ ‖F y-G y‖+‖G y‖ := norm_add_le _ _
      _ ≤ _ := by linarith [hclose y,hM y])
  have hgi : Integrable G (freqMeasure d 1) := Integrable.of_bound hg.aestronglyMeasurable M (Eventually.of_forall hM)
  have hI : ‖(∫ y, F y ∂freqMeasure d 1)-(∫ y, G y ∂freqMeasure d 1)‖≤ε/3 := by
    rw [← integral_sub hfi hgi]
    apply (norm_integral_le_integral_norm _).trans
    calc
      _ ≤ ∫ _y : Frequency d, ε/3 ∂freqMeasure d 1 :=
        integral_mono_ae (hfi.sub hgi).norm (integrable_const _) (Eventually.of_forall hclose)
      _ = _ := by simp [Measure.real,freqMeasure_mass_one]
  obtain ⟨B,hB⟩ := eventually_atTop.1 (grid_poly_eventual_candidate hG)
  refine ⟨max B 1,fun m hm => ?_⟩
  rw [dist_eq_norm]
  have J := gridAverage_error_candidate m (by omega) F G (ε/3) (by positivity) hclose
  rw [hB m (by omega)] at J
  calc
    _ = ‖(gridAverage m F-∫ y, G y ∂freqMeasure d 1)+((∫ y, G y ∂freqMeasure d 1)-(∫ y, F y ∂freqMeasure d 1))‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ < ε := by rw [norm_sub_rev] at hI; linarith

/-- Fourier polynomials, not only Hartley polynomials, belong to the exact
character class. -/
theorem charPoly_fourier_candidate {d : ℕ} (f : FinSeq d) : CharacterPolynomial d (fourier 1 f) := by
  have E : fourier 1 f = fun y => ∑ n ∈ f.support, f n*fourierKernel (phase 1 n y) := by
    funext y; rw [fourier_finsupp_partial]; simp [fourierPartial]
  rw [E]
  exact charPoly_finset_sum _ _ (fun n _ => CharacterPolynomial.term n (f n))

end Hartley
