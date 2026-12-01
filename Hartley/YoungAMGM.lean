import Hartley.YoungExtension

open scoped BigOperators
namespace Hartley

/-! Direct finite-exponent Young argument. The three weights are
1/p-1/r, 1/q-1/r, and 1/r. This module does not assume interpolation
or a convolution bound. It starts with normalized nonnegative masses. -/

/-- Three-factor normalized Hölder inequality, including zero weights. -/
theorem normalized_holder_three {X : Type*} (s : Finset X)
    (A B C : X → ℝ) (α β γ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hw : α+β+γ=1)
    (hA : ∀ x ∈ s, 0 ≤ A x) (hB : ∀ x ∈ s, 0 ≤ B x)
    (hC : ∀ x ∈ s, 0 ≤ C x)
    (sA : ∑ x ∈ s, A x ≤ 1) (sB : ∑ x ∈ s, B x ≤ 1)
    (sC : ∑ x ∈ s, C x ≤ 1) :
    ∑ x ∈ s, (A x)^α * (B x)^β * (C x)^γ ≤ 1 := by
  calc
    _ ≤ ∑ x ∈ s, (α*A x + β*B x + γ*C x) :=
      Finset.sum_le_sum fun x hx => Real.geom_mean_le_arith_mean3_weighted
        hα hβ hγ (hA x hx) (hB x hx) (hC x hx) hw
    _ = α*(∑ x ∈ s, A x) + β*(∑ x ∈ s, B x) + γ*(∑ x ∈ s, C x) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ α*1+β*1+γ*1 := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left sA hα)
        (mul_le_mul_of_nonneg_left sB hβ)) (mul_le_mul_of_nonneg_left sC hγ)
    _ = 1 := by linarith

/-- Algebraic power splitting in the positive row-mass case. Zero input
masses are handled explicitly, including α=0 or β=0. -/
theorem young_power_split (a₀ b₀ c α β γ : ℝ)
    (ha : 0 ≤ a₀) (hb : 0 ≤ b₀) (hc : 0 < c)
    (hγ : 0 < γ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    a₀^(α+γ) * b₀^(β+γ) =
      c^γ * (a₀^α * b₀^β * (a₀*b₀/c)^γ) := by
  by_cases ha0 : a₀ = 0
  · subst a₀
    simp [Real.zero_rpow (by linarith : α+γ ≠ 0), Real.zero_rpow hγ.ne']
  by_cases hb0 : b₀ = 0
  · subst b₀
    simp [Real.zero_rpow (by linarith : β+γ ≠ 0), Real.zero_rpow hγ.ne']
  have ha' : 0 < a₀ := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0 < b₀ := lt_of_le_of_ne hb (Ne.symm hb0)
  have hc' : c^γ ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  rw [Real.rpow_add ha', Real.rpow_add hb', Real.div_rpow (mul_nonneg ha hb) hc.le,
    Real.mul_rpow ha hb]
  field_simp [hc'] <;> ring

/-- For a normalized row, its convolution amplitude is bounded by the
1/r power of its overlap mass. No lower bound on an individual mass is needed. -/
theorem normalized_young_row {X : Type*} (s : Finset X) (A B : X → ℝ)
    (α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hw : α+β+γ=1) (hA : ∀ x ∈ s, 0 ≤ A x) (hB : ∀ x ∈ s, 0 ≤ B x)
    (sA : ∑ x ∈ s, A x ≤ 1) (sB : ∑ x ∈ s, B x ≤ 1) :
    (∑ x ∈ s, (A x)^(α+γ) * (B x)^(β+γ)) ≤
      (∑ x ∈ s, A x * B x)^γ := by
  let c : ℝ := ∑ x ∈ s, A x * B x
  have hc : 0 ≤ c := Finset.sum_nonneg fun x hx => mul_nonneg (hA x hx) (hB x hx)
  change _ ≤ c^γ
  by_cases hc0 : c = 0
  · have hterm : ∀ x ∈ s, A x * B x = 0 := by
      intro x hx
      have H : A x * B x ≤ c := Finset.single_le_sum
        (fun y hy => mul_nonneg (hA y hy) (hB y hy)) hx
      rw [hc0] at H
      exact le_antisymm H (mul_nonneg (hA x hx) (hB x hx))
    have E : (∑ x ∈ s, (A x)^(α+γ) * (B x)^(β+γ)) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rcases mul_eq_zero.mp (hterm x hx) with ha | hb
      · simp [ha, Real.zero_rpow (by linarith : α+γ ≠ 0)]
      · simp [hb, Real.zero_rpow (by linarith : β+γ ≠ 0)]
    rw [E, hc0, Real.zero_rpow hγ.ne']
  · have hc' : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have sC : (∑ x ∈ s, A x * B x / c) ≤ 1 := by
      rw [← Finset.sum_div]
      change c/c ≤ 1
      rw [div_self hc0]
    have H := normalized_holder_three s A B (fun x => A x*B x/c) α β γ hα hβ hγ.le hw
      hA hB (fun x hx => div_nonneg (mul_nonneg (hA x hx) (hB x hx)) hc) sA sB sC
    calc
      _ = ∑ x ∈ s, c^γ * ((A x)^α * (B x)^β * (A x*B x/c)^γ) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact young_power_split (A x) (B x) c α β γ (hA x hx) (hB x hx) hc' hγ hα hβ
      _ = c^γ * (∑ x ∈ s, (A x)^α * (B x)^β * (A x*B x/c)^γ) := by rw [Finset.mul_sum]
      _ ≤ c^γ * 1 := mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hc _)
      _ = c^γ := mul_one _

/-- Summation of the row estimate. The matrix mass condition is exactly
what translation invariance of counting measure supplies. -/
theorem normalized_young_matrix {X Y : Type*} (s : Finset X) (t : Finset Y)
    (A : X → ℝ) (B : Y → X → ℝ) (α β γ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 < γ) (hw : α+β+γ=1)
    (hA : ∀ x ∈ s, 0 ≤ A x) (hB : ∀ z ∈ t, ∀ x ∈ s, 0 ≤ B z x)
    (sA : ∑ x ∈ s, A x ≤ 1) (sB : ∀ z ∈ t, ∑ x ∈ s, B z x ≤ 1)
    (sMass : ∑ z ∈ t, ∑ x ∈ s, A x * B z x ≤ 1) :
    (∑ z ∈ t, (∑ x ∈ s, (A x)^(α+γ) * (B z x)^(β+γ))^(1/γ)) ≤ 1 := by
  refine le_trans (Finset.sum_le_sum ?_) sMass
  intro z hz
  let c := ∑ x ∈ s, A x * B z x
  have hc : 0 ≤ c := Finset.sum_nonneg fun x hx => mul_nonneg (hA x hx) (hB z hz x hx)
  have H := normalized_young_row s A (B z) α β γ hα hβ hγ hw hA (hB z hz) sA (sB z hz)
  have hL : 0 ≤ ∑ x ∈ s, (A x)^(α+γ) * (B z x)^(β+γ) :=
    Finset.sum_nonneg fun x hx => mul_nonneg (Real.rpow_nonneg (hA x hx) _) (Real.rpow_nonneg (hB z hz x hx) _)
  calc
    _ ≤ (c^γ)^(1/γ) := Real.rpow_le_rpow hL H (by positivity)
    _ = c := by
      rw [← Real.rpow_mul hc]
      have E : γ*(1/γ)=1 := by field_simp [hγ.ne']
      rw [E, Real.rpow_one]

/-- Reindex a finite partial mass into the support of a nonnegative function.
No infinite-series or measure-theory hypotheses are needed. -/
theorem finite_mass_reindex {X Y : Type*} [DecidableEq Y] (s : Finset X) (t : Finset Y)
    (e : X → Y) (he : Function.Injective e) (b₀ : Y → ℝ)
    (hb : ∀ y, 0 ≤ b₀ y) (hs : ∀ y ∉ t, b₀ y = 0) :
    (∑ x ∈ s, b₀ (e x)) ≤ ∑ y ∈ t, b₀ y := by
  classical
  have E : (∑ y ∈ s.image e ∪ t, b₀ y) = ∑ y ∈ t, b₀ y := by
    symm
    apply Finset.sum_subset (Finset.subset_union_right)
    intro y _ hy
    exact hs y hy
  calc
    _ = ∑ y ∈ s.image e, b₀ y := (Finset.sum_image (fun x _ y _ h => he h)).symm
    _ ≤ ∑ y ∈ s.image e ∪ t, b₀ y := Finset.sum_le_sum_of_subset_of_nonneg
      Finset.subset_union_left (fun y _ _ => hb y)
    _ = _ := E

/-- Direct finite-exponent Young moment inequality on the additive group.
A and B are the normalized p- and q-power masses; output is arbitrary finite t. -/
theorem normalized_young_convolution {X : Type*} [AddCommGroup X] [DecidableEq X]
    (s v t : Finset X) (A B : X → ℝ) (α β γ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 < γ) (hw : α+β+γ=1)
    (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x)
    (hBs : ∀ x ∉ v, B x = 0)
    (sA : ∑ x ∈ s, A x ≤ 1) (sB : ∑ x ∈ v, B x ≤ 1) :
    (∑ z ∈ t, (∑ x ∈ s, (A x)^(α+γ) * (B (z-x))^(β+γ))^(1/γ)) ≤ 1 := by
  apply normalized_young_matrix s t A (fun z x => B (z-x)) α β γ hα hβ hγ hw
    (fun x _ => hA x) (fun z _ x _ => hB (z-x)) sA
  · intro z hz
    exact (finite_mass_reindex s v (fun x => z-x) (by intro x y h; have E := congrArg (fun a => z-a) h; simpa using E) B hB hBs).trans sB
  · rw [Finset.sum_comm]
    calc
      _ = ∑ x ∈ s, A x * (∑ z ∈ t, B (z-x)) := by simp only [Finset.mul_sum]
      _ ≤ ∑ x ∈ s, A x * 1 := by
        apply Finset.sum_le_sum
        intro x hx
        apply mul_le_mul_of_nonneg_left _ (hA x)
        exact (finite_mass_reindex t v (fun z => z-x) (by intro z w h; have E := congrArg (fun a => a+x) h; simpa using E) B hB hBs).trans sB
      _ ≤ 1 := by simpa using sA

/-- Exponents in the manuscript give precisely the AM–GM weights. -/
theorem young_real_weights (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpr : p ≤ r) (hqr : q ≤ r) (h : 1/p+1/q=1+1/r) :
    0 ≤ 1/p-1/r ∧ 0 ≤ 1/q-1/r ∧ 0 < 1/r ∧
      (1/p-1/r)+(1/q-1/r)+1/r=1 := by
  exact ⟨sub_nonneg.mpr (one_div_le_one_div_of_le hp hpr),
    sub_nonneg.mpr (one_div_le_one_div_of_le hq hqr), one_div_pos.mpr hr, by linarith⟩

/-- Normalizing the p-power mass recovers the normalized input amplitude. -/
theorem normalized_power_amplitude (a₀ M p : ℝ) (ha : 0 ≤ a₀)
    (hM : 0 < M) (hp : 0 < p) :
    (a₀^p/M)^(1/p) = a₀ / M^(1/p) := by
  rw [Real.div_rpow (Real.rpow_nonneg ha _) hM.le, ← Real.rpow_mul ha]
  have E : p*(1/p)=1 := by field_simp [hp.ne']
  rw [E, Real.rpow_one]

/-- The direct complex finite-sum Young inequality in normalized form.
All exponents are finite and both input p-moments are positive. The sums
are the manuscript's unweighted finite Fourier-convolution partial sums.
This bridges the probability-mass theorem to complex convolution itself. -/
theorem finite_complex_young_normalized {X : Type*} [AddCommGroup X] [DecidableEq X]
    (s v t : Finset X) (f g : X → ℂ) (p q r : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hpr : p ≤ r) (hqr : q ≤ r)
    (he : 1/p+1/q=1+1/r) (hg : ∀ x ∉ v, g x = 0)
    (hM : 0 < ∑ x ∈ s, ‖f x‖^p) (hN : 0 < ∑ x ∈ v, ‖g x‖^q) :
    (∑ z ∈ t, (‖∑ x ∈ s, f x*g (z-x)‖ /
      ((∑ x ∈ s, ‖f x‖^p)^(1/p) * (∑ x ∈ v, ‖g x‖^q)^(1/q)))^r) ≤ 1 := by
  let M : ℝ := ∑ x ∈ s, ‖f x‖^p
  let N : ℝ := ∑ x ∈ v, ‖g x‖^q
  let A (x : X) : ℝ := ‖f x‖^p/M
  let B (x : X) : ℝ := ‖g x‖^q/N
  let D := M^(1/p)*N^(1/q)
  have hD : 0 < D := mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hN _)
  have ha : ∀ x, 0 ≤ A x := fun x => div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hM.le
  have hb : ∀ x, 0 ≤ B x := fun x => div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hN.le
  have hbs : ∀ x ∉ v, B x = 0 := by
    intro x hx
    simp [B, hg x hx, Real.zero_rpow hq.ne']
  have sa : ∑ x ∈ s, A x ≤ 1 := by
    simp only [A, ← Finset.sum_div]
    change M/M ≤ 1
    rw [div_self hM.ne']
  have sb : ∑ x ∈ v, B x ≤ 1 := by
    simp only [B, ← Finset.sum_div]
    change N/N ≤ 1
    rw [div_self hN.ne']
  obtain ⟨ha',hb',hc',hw⟩ := young_real_weights p q r hp hq hr hpr hqr he
  have H := normalized_young_convolution s v t A B (1/p-1/r) (1/q-1/r) (1/r)
    ha' hb' hc' hw ha hb hbs sa sb
  have ep : 1/p-1/r+1/r=1/p := by ring
  have eq : 1/q-1/r+1/r=1/q := by ring
  have er : 1/(1/r)=r := by field_simp [hr.ne']
  rw [ep,eq,er] at H
  refine le_trans (Finset.sum_le_sum ?_) H
  intro z hz
  change (‖∑ x ∈ s, f x*g (z-x)‖/D)^r ≤ _
  apply Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hD.le) _ hr.le
  calc
    _ ≤ (∑ x ∈ s, ‖f x*g (z-x)‖)/D :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) hD.le
    _ = ∑ x ∈ s, (A x)^(1/p)*(B (z-x))^(1/q) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x hx
      rw [norm_mul]
      change ‖f x‖ * ‖g (z-x)‖ / (M^(1/p)*N^(1/q)) =
        (‖f x‖^p/M)^(1/p) * (‖g (z-x)‖^q/N)^(1/q)
      rw [normalized_power_amplitude _ M p (norm_nonneg _) hM hp,
        normalized_power_amplitude _ N q (norm_nonneg _) hN hq]
      field_simp [(Real.rpow_pos_of_pos hM (1/p)).ne',
        (Real.rpow_pos_of_pos hN (1/q)).ne'] <;> ring

end Hartley
