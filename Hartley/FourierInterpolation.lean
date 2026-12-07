import Hartley.FourierQuadrature

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
namespace Hartley

section Gram

-- Decidability is needed while elaborating the Gram hypothesis itself.
attribute [local instance] Classical.propDecidable

/-- Exact finite-dimensional Gram identity implies a weighted square-moment
isometry. The matrix need not be square. -/
theorem matrix_gram_l2_candidate {I J : Type*} [Fintype I] [Fintype J]
    (K : I → J → ℂ) (w : J → ℝ)
    (hG : ∀ i l, (∑ j, (w j:ℂ)*K i j*(starRingEnd ℂ) (K l j)) = if i=l then 1 else 0)
    (x : I → ℂ) : weightedPower w 2 (matrixApply K x) = weightedPower (fun _ => 1) 2 x := by
  classical
  have H : (∑ j, (w j:ℂ)*matrixApply K x j*(starRingEnd ℂ) (matrixApply K x j)) =
      ∑ i, x i*(starRingEnd ℂ) (x i) := by
    calc
      _ = ∑ j, ∑ i, ∑ l, ((w j:ℂ)*K i j*(starRingEnd ℂ) (K l j))*(x i*(starRingEnd ℂ) (x l)) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [matrixApply, map_sum, map_mul]
        calc
          _ = (∑ i, (w j : ℂ) * (K i j * x i)) *
              (∑ l, (starRingEnd ℂ) (K l j) * (starRingEnd ℂ) (x l)) := by
            rw [← Finset.mul_sum]
          _ = _ := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro l hl
            ring
      _ = ∑ i, ∑ l, (∑ j, (w j:ℂ)*K i j*(starRingEnd ℂ) (K l j))*(x i*(starRingEnd ℂ) (x l)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
      _ = _ := by
        simp_rw [hG]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_eq_single i]
        · simp
        · intro l hl hne
          rw [if_neg (Ne.symm hne), zero_mul]
        · simp
  have Hreal : (((∑ j, w j * ‖matrixApply K x j‖ ^ 2 : ℝ)) : ℂ) =
      (((∑ i, ‖x i‖ ^ 2 : ℝ)) : ℂ) := by
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      mul_assoc, Complex.mul_conj, ← Complex.sq_norm] using H
  simpa only [weightedPower, Real.rpow_two, one_mul, Complex.ofReal_re] using
    congrArg Complex.re Hreal

end Gram

noncomputable def quadratureMatrix {d : ℕ} (s : Finset (Lattice d)) (m : ℕ)
    (n : {n // n ∈ s}) (k : Fin d → Fin m) : ℂ := fourierKernel (phase 1 n.val (gridSample m k))

/-- For a fixed finite lattice support, all character Gram entries are exact
on every sufficiently fine sample grid, simultaneously for all coefficients. -/
theorem quadrature_matrix_gram_eventual_candidate {d : ℕ} (s : Finset (Lattice d)) :
    ∀ᶠ m : ℕ in atTop, ∀ i l : {n // n ∈ s},
      (∑ k : Fin d → Fin m, ((((m:ℝ)^d)⁻¹):ℂ)*quadratureMatrix s m i k*
        (starRingEnd ℂ) (quadratureMatrix s m l k)) = if i=l then 1 else 0 := by
  classical
  have H (i l : {n // n ∈ s}) : ∀ᶠ m : ℕ in atTop,
      gridAverage m (fun y => fourierKernel (phase 1 (i.val-l.val) y)) = if i=l then 1 else 0 := by
    filter_upwards [grid_character_eventual_candidate (i.val-l.val)] with m hm
    rw [hm, freq_character_integral]
    by_cases h : i = l
    · subst l
      simp
    · have hv : i.val ≠ l.val := fun e => h (Subtype.ext e)
      simp [h, sub_ne_zero.mpr hv]
  have E : ∀ᶠ m : ℕ in atTop, ∀ i l : {n // n ∈ s},
      gridAverage m (fun y => fourierKernel (phase 1 (i.val-l.val) y)) = if i=l then 1 else 0 := by
    exact Filter.eventually_all.2 (fun i => Filter.eventually_all.2 (H i))
  filter_upwards [E] with m hm i l
  rw [← hm i l]
  unfold gridAverage quadratureMatrix
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  -- Normalize both cast forms, including a cast already pushed inside a power.
  simp only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [fourier_kernel_conjugate, mul_assoc, ← fourierKernel_add,
    ← phase_neg_lattice, ← phase_add_lattice, ← sub_eq_add_neg]

/-- Fourier moment convergence for arbitrary positive finite exponents. -/
theorem grid_fourier_power_limit_candidate {d : ℕ} (f : FinSeq d) (q : ℝ) (hq : 0<q) :
    Tendsto (fun m : ℕ => ((m:ℝ)^d)⁻¹ * ∑ k : Fin d → Fin m, ‖fourier 1 f (gridSample m k)‖^q)
      atTop (𝓝 (∫ y, ‖fourier 1 f y‖^q ∂freqMeasure d 1)) := by
  have hF := charPoly_fourier_candidate f
  obtain ⟨hc,_,_⟩ := charPoly_continuous_bounded hF
  have H := grid_uniform_limit_candidate (fun y => (((Complex.normSq (fourier 1 f y))^(q/2):ℝ):ℂ))
    (Complex.continuous_ofReal.comp ((Real.continuous_rpow_const (by positivity)).comp (Complex.continuous_normSq.comp hc)))
    (charPoly_normPower_approx hF q hq)
  have E (z : ℂ) : (Complex.normSq z)^(q/2) = ‖z‖^q := by
    rw [← Complex.sq_norm,← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg z)]
    congr 1; ring
  simp_rw [E,integral_complex_ofReal] at H
  have C (m : ℕ) : gridAverage m (fun y => ((‖fourier 1 f y‖^q : ℝ) : ℂ)) =
      ((((m : ℝ)^d)⁻¹ * ∑ k : Fin d → Fin m, ‖fourier 1 f (gridSample m k)‖^q : ℝ) : ℂ) := by
    simp only [gridAverage, Complex.ofReal_mul, Complex.ofReal_sum,
      Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
  simp_rw [C] at H
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.continuousAt.tendsto.comp H)

/-- Actual Fourier upper bound on c00. Normalize by the input p norm,
apply the sampled matrix theorem, then pass to the continuous measure.
This is a source proof attempt, not an invocation of a Fourier HY axiom. -/
theorem fourier_finite_interior_candidate {d : ℕ} (p : ℝ≥0∞) (hp : 1<p) (hp2 : p<2)
    (f : FinSeq d) : freqNorm 1 (Targets.conjExp p) (fourier 1 f) ≤ seqNorm 1 p f := by
  classical
  let q := Targets.conjExp p
  obtain ⟨hq,hqt,P,Q,hqp⟩ := interior_conjugate_candidate p hp hp2
  have hp0 : p≠0 := ne_of_gt (zero_lt_one.trans hp)
  have hpt : p≠⊤ := ne_of_lt (hp2.trans (by norm_num))
  have hpR : p.toReal<2 := by
    have H : p.toReal < (2:ℝ≥0∞).toReal :=
      ENNReal.toReal_strict_mono (by norm_num) hp2
    simpa using H
  by_cases hf : f=0
  · subst f
    have hz : fourier (d := d) 1 (0 : Seq d) = 0 := by
      funext y
      simp [fourier]
    change freqNorm 1 (Targets.conjExp p) (fourier 1 (0 : Seq d)) ≤
      seqNorm 1 p (0 : Seq d)
    rw [hz, freqNorm, eLpNorm_zero]
    exact zero_le _
  let s := f.support
  let S := ∑ n ∈ s, ‖f n‖^p.toReal
  have hS : 0<S := finsupp_moment_pos f hf _
  let R := S^(1/p.toReal)
  have hR : 0<R := Real.rpow_pos_of_pos hS _
  have hRp : R^p.toReal=S := by
    unfold R
    rw [← Real.rpow_mul hS.le,one_div,inv_mul_cancel₀ (by linarith : p.toReal≠0),Real.rpow_one]
  let x : {n // n ∈ s} → ℂ := fun n => f n.val/(R:ℂ)
  have hx : weightedPower (fun _ : {n // n ∈ s} => 1) p.toReal x = 1 := by
    unfold weightedPower x
    have E (n : {n // n ∈ s}) :
        1 * ‖f n.val / (R : ℂ)‖^p.toReal = ‖f n.val‖^p.toReal / R^p.toReal := by
      rw [one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
        Real.div_rpow (norm_nonneg _) hR.le]
    simp only [E]
    rw [← Finset.sum_div]
    have A : (∑ n : {n // n ∈ s}, ‖f n.val‖^p.toReal) = S := by
      simpa [s, S] using (Finset.sum_attach s (fun n => ‖f n‖^p.toReal))
    rw [A, hRp, div_self hS.ne']
  let θ := 2*(1-1/p.toReal)
  have ht : θ ∈ Set.Icc (0:ℝ) 1 := by
    have h₁ : 1/p.toReal≤1 := (div_le_one (by linarith)).2 (by linarith)
    have h₂ : 1/2≤1/p.toReal := (div_le_div_iff₀ (by norm_num) (by linarith)).2 (by linarith)
    constructor <;> dsimp [θ] <;> linarith
  have hcenter : p.toReal*(1-θ/2)=1 := by dsimp [θ]; field_simp [show p.toReal≠0 by linarith]; ring
  have hPQ : (q.toReal-1)*p.toReal=q.toReal := by
    have H := hqp
    field_simp [show p.toReal≠0 by linarith] at H
    linarith
  have H : ∀ᶠ m : ℕ in atTop,
      ((m:ℝ)^d)⁻¹ * ∑ k : Fin d → Fin m, ‖fourier 1 f (gridSample m k)‖^q.toReal ≤ R^q.toReal := by
    filter_upwards [quadrature_matrix_gram_eventual_candidate s,eventually_ge_atTop 1] with m hm hm1
    let K := quadratureMatrix s m
    let w : (Fin d → Fin m) → ℝ := fun _ => ((m:ℝ)^d)⁻¹
    have HL2 (u : {n // n ∈ s} → ℂ) :
        weightedPower w 2 (matrixApply K u) ≤ weightedPower (fun _ => 1) 2 u := by
      apply le_of_eq
      apply matrix_gram_l2_candidate K w
      intro i l
      -- Split the diagonal before simplifying: the two Gram statements
      -- may use different decidability instances for subtype equality.
      by_cases hil : i = l
      · simpa only [K, w, Complex.ofReal_inv, Complex.ofReal_pow,
          Complex.ofReal_natCast, if_pos hil] using hm i l
      · simpa only [K, w, Complex.ofReal_inv, Complex.ofReal_pow,
          Complex.ofReal_natCast, if_neg hil] using hm i l
    have B := matrix_normalized_HY_candidate K w (by intro j; positivity) 1 zero_le_one
      (by intro i j; simp [K,quadratureMatrix,fourierKernel_norm]) HL2 p.toReal q.toReal θ
      P (by linarith) hPQ ht hcenter x hx
    rw [Real.one_rpow] at B
    have hM : 0≤weightedPower w q.toReal (matrixApply K x) := by
      exact Finset.sum_nonneg (fun k _ => mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))
    have BM := Real.rpow_le_rpow (Real.rpow_nonneg hM _) B (by linarith : 0≤q.toReal)
    rw [← Real.rpow_mul hM,one_div,inv_mul_cancel₀ (by linarith : q.toReal≠0),Real.rpow_one,Real.one_rpow] at BM
    have EM (k : Fin d → Fin m) : matrixApply K x k = fourier 1 f (gridSample m k)/(R:ℂ) := by
      unfold matrixApply K quadratureMatrix x
      rw [fourier_finsupp_partial]
      simp only [fourierPartial, Complex.ofReal_one, one_pow, one_mul]
      calc
        _ = ∑ n : {n // n ∈ s}, (f n.val * fourierKernel (phase 1 n.val (gridSample m k))) / (R : ℂ) := by
          apply Finset.sum_congr rfl
          intro n hn
          ring
        _ = _ := by
          rw [← Finset.sum_div]
          have A : (∑ n : {n // n ∈ s}, f n.val * fourierKernel (phase 1 n.val (gridSample m k))) =
              ∑ n ∈ f.support, f n * fourierKernel (phase 1 n (gridSample m k)) := by
            simpa [s] using (Finset.sum_attach s (fun n => f n * fourierKernel (phase 1 n (gridSample m k))))
          rw [A]
    have EP (k : Fin d → Fin m) : w k * ‖matrixApply K x k‖^q.toReal =
        (w k * ‖fourier 1 f (gridSample m k)‖^q.toReal) / R^q.toReal := by
      rw [EM, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
        Real.div_rpow (norm_nonneg _) hR.le, mul_div_assoc]
    unfold weightedPower at BM
    simp only [EP] at BM
    rw [← Finset.sum_div] at BM
    have Bscaled := (div_le_iff₀ (Real.rpow_pos_of_pos hR q.toReal)).mp BM
    change (∑ k : Fin d → Fin m, ((m : ℝ)^d)⁻¹ * ‖fourier 1 f (gridSample m k)‖^q.toReal) ≤
      1 * R^q.toReal at Bscaled
    rw [← Finset.mul_sum, one_mul] at Bscaled
    exact Bscaled
  have L := grid_fourier_power_limit_candidate f q.toReal (by linarith)
  have B := le_of_tendsto L H
  obtain ⟨hc,M,hM⟩ := charPoly_continuous_bounded (charPoly_fourier_candidate f)
  letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  rw [freqNorm,bounded_eLpNorm_formula _ hc M ((norm_nonneg _).trans (hM 0)) hM q (ne_of_gt ((zero_le (2 : ℝ≥0∞)).trans_lt hq)) hqt,
    seqNorm_finite_real s _ p hp0 hpt (fun n hn => Finsupp.notMem_support_iff.mp hn)]
  have E : (ENNReal.ofReal (R^q.toReal))^(1/q.toReal)=ENNReal.ofReal R := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hR.le _) (by positivity),
      ← Real.rpow_mul hR.le,div_eq_mul_inv,one_mul,mul_inv_cancel₀ (by linarith : q.toReal≠0),Real.rpow_one]
  exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal B) (by positivity)).trans_eq E

/-- All p in the original finite-support sharp constant target, with physical
spacing restored. Full Lp extension and compatibility still require the
infinite-dimensional L² theory. -/
theorem fourierHY_finite_constant_candidate : Targets.FourierHY := by
  intro d h p hd hh hp hp2
  apply le_antisymm _ (fourier_C_lower_all_candidate d h hh hd p hp hp2)
  rcases eq_or_lt_of_le hp with he | hi
  · subst p; exact (C_fourier_one_candidate d h hd hh).le
  rcases eq_or_lt_of_le hp2 with he | hi2
  · subst p
    rw [(scaling_candidate d h 2 hd hh (by norm_num) (by norm_num)).1]
    exact (C_two_from_finite_isometry (@fourier d) fourier_finite_l2_candidate).le
  rw [(scaling_candidate d h p hd hh hp hp2).1]
  unfold Targets.C
  apply iSup_le
  intro f
  have hf : (f.val : Seq d)≠0 := by intro E; apply f.property; ext n; exact congrFun E n
  have hp0 : p≠0 := ne_of_gt (zero_lt_one.trans_le hp)
  exact (ENNReal.div_le_iff (seqNorm_ne_zero_of_ne_zero 1 (by norm_num) p hp0 _ hf)
    (finsupp_seqMem 1 (by norm_num) p hp0 f.val).2.ne).2 (by simpa using fourier_finite_interior_candidate p hi hi2 f.val)

theorem strict_separation_integrated_candidate : Targets.StrictSeparation :=
  strict_separation_from_fourier_candidate fourierHY_finite_constant_candidate

example : Targets.FourierHY := fourierHY_finite_constant_candidate
example : Targets.StrictSeparation := strict_separation_integrated_candidate

end Hartley
