import Hartley.FiniteInversion

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
namespace Hartley

/-- Finite character polynomials on the actual covering space, with the
negative sign convention of the manuscript. -/
inductive CharacterPolynomial (d : ℕ) : (Frequency d → ℂ) → Prop
  | zero : CharacterPolynomial d (fun _ => 0)
  | term (n : Lattice d) (c : ℂ) : CharacterPolynomial d
      (fun y => c * fourierKernel (phase 1 n y))
  | add {F G} : CharacterPolynomial d F → CharacterPolynomial d G →
      CharacterPolynomial d (fun y => F y + G y)

theorem charPoly_mul_term {d : ℕ} {F : Frequency d → ℂ}
    (hF : CharacterPolynomial d F) (n : Lattice d) (c : ℂ) :
    CharacterPolynomial d (fun y => F y * (c * fourierKernel (phase 1 n y))) := by
  induction hF with
  | zero => simpa using (CharacterPolynomial.zero (d := d))
  | term m b =>
    have E : (fun y : Frequency d => (b * fourierKernel (phase 1 m y)) *
        (c * fourierKernel (phase 1 n y))) =
        fun y => (b*c) * fourierKernel (phase 1 (m+n) y) := by
      funext y
      rw [phase_add_lattice, fourierKernel_add]
      ring
    rw [E]
    exact CharacterPolynomial.term _ _
  | add hG hH ihG ihH =>
    simp only [add_mul]
    exact CharacterPolynomial.add ihG ihH

theorem charPoly_mul {d : ℕ} {F G : Frequency d → ℂ}
    (hF : CharacterPolynomial d F) (hG : CharacterPolynomial d G) :
    CharacterPolynomial d (fun y => F y * G y) := by
  induction hG with
  | zero => simpa using (CharacterPolynomial.zero (d := d))
  | term n c => exact charPoly_mul_term hF n c
  | add hG hH ihG ihH =>
    simp only [mul_add]
    exact CharacterPolynomial.add ihG ihH

theorem charPoly_pow {d : ℕ} {F : Frequency d → ℂ}
    (hF : CharacterPolynomial d F) (k : ℕ) :
    CharacterPolynomial d (fun y => F y ^ k) := by
  induction k with
  | zero =>
    simpa [phase, fourierKernel] using
      (CharacterPolynomial.term (d := d) 0 1)
  | succ k ih =>
    simp only [pow_succ]
    exact charPoly_mul ih hF

theorem charPoly_finset_sum {d : ℕ} {X : Type*} (s : Finset X)
    (F : X → Frequency d → ℂ) (h : ∀ x ∈ s, CharacterPolynomial d (F x)) :
    CharacterPolynomial d (fun y => ∑ x ∈ s, F x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (CharacterPolynomial.zero (d := d))
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact CharacterPolynomial.add (h x (Finset.mem_insert_self _ _))
      (ih (fun z hz => h z (Finset.mem_insert_of_mem hz)))

theorem charPoly_joint {d : ℕ} (f : FinSeq d) :
    CharacterPolynomial d (jointHartley 1 f) := by
  have E : jointHartley 1 f = fun y => ∑ n ∈ f.support,
      ((f n * a) * fourierKernel (phase 1 n y) +
       (f n * b) * fourierKernel (phase 1 (-n) y)) := by
    funext y
    rw [joint_finsupp_partial]
    simp only [jointPartial, Complex.ofReal_one, one_pow, one_mul]
    apply Finset.sum_congr rfl
    intro n hn
    rw [phase_neg_lattice, cas_fourier_kernel]
    ring
  rw [E]
  exact charPoly_finset_sum _ _ (fun n _ => CharacterPolynomial.add
    (CharacterPolynomial.term n (f n*a)) (CharacterPolynomial.term (-n) (f n*b)))

theorem charPoly_continuous_bounded {d : ℕ} {F : Frequency d → ℂ}
    (hF : CharacterPolynomial d F) : Continuous F ∧ ∃ M : ℝ, ∀ y, ‖F y‖ ≤ M := by
  induction hF with
  | zero => exact ⟨continuous_const, 0, by simp⟩
  | term n c =>
    refine ⟨continuous_const.mul (fourierKernel_continuous.comp (phase_continuous 1 n)), ‖c‖, ?_⟩
    intro y
    simp [norm_mul, fourierKernel_norm]
  | add hG hH ihG ihH =>
    obtain ⟨cG,M,hM⟩ := ihG
    obtain ⟨cH,L,hL⟩ := ihH
    exact ⟨cG.add cH,M+L,fun y => (norm_add_le _ _).trans (add_le_add (hM y) (hL y))⟩

/-- Exact eventual moments for every finite character polynomial, including
products and all natural powers. Not a claim about general continuous functions. -/
theorem charPoly_eventual_integral {d : ℕ} {F : Frequency d → ℂ}
    (hF : CharacterPolynomial d F) :
    ∀ᶠ N : ℕ in atTop,
      (∫ t, F (curve (N : ℤ) t) ∂circleInterval) = ∫ y, F y ∂freqMeasure d 1 := by
  letI : IsFiniteMeasure circleInterval := ⟨by rw [circleInterval_mass]; exact ENNReal.one_lt_top⟩
  letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  have ib (G : Frequency d → ℂ) (hG : CharacterPolynomial d G) :
      Integrable G (freqMeasure d 1) := by
    obtain ⟨hc,M,hM⟩ := charPoly_continuous_bounded hG
    exact Integrable.of_bound hc.aestronglyMeasurable M (Eventually.of_forall hM)
  have ic (G : Frequency d → ℂ) (hG : CharacterPolynomial d G) (N : ℕ) :
      Integrable (fun t => G (curve (N : ℤ) t)) circleInterval := by
    obtain ⟨hc,M,hM⟩ := charPoly_continuous_bounded hG
    have hc' : Continuous (curve (d := d) (N : ℤ)) := by unfold curve; fun_prop
    exact Integrable.of_bound (hc.comp hc').aestronglyMeasurable M
      (Eventually.of_forall (fun t => hM _))
  induction hF with
  | zero => exact Eventually.of_forall (fun N => by simp)
  | term n c =>
    obtain ⟨B,hB⟩ := curve_character_eventual n
    filter_upwards [eventually_ge_atTop B] with N hN
    simp only [integral_const_mul]
    rw [hB N hN]
  | add hG hH ihG ihH =>
    filter_upwards [ihG,ihH] with N hN hN'
    rw [integral_add (ic _ hG N) (ic _ hH N), integral_add (ib _ hG) (ib _ hH), hN, hN']

/-- Conjugation reverses the integer character frequency. -/
theorem charPoly_conj {d : ℕ} {F : Frequency d → ℂ}
    (hF : CharacterPolynomial d F) :
    CharacterPolynomial d (fun y => (starRingEnd ℂ) (F y)) := by
  induction hF with
  | zero => simpa using (CharacterPolynomial.zero (d := d))
  | term n c =>
    have E : (fun y : Frequency d => (starRingEnd ℂ) (c * fourierKernel (phase 1 n y))) =
        fun y => (starRingEnd ℂ) c * fourierKernel (phase 1 (-n) y) := by
      funext y
      rw [map_mul, phase_neg_lattice]
      congr 1
      unfold fourierKernel
      rw [← Complex.exp_conj]
      simp <;> ring
    rw [E]
    exact CharacterPolynomial.term _ _
  | add hG hH ihG ihH =>
    simp only [map_add]
    exact CharacterPolynomial.add ihG ihH

/-- Exact even moments of a finite Hartley polynomial along the compression
curve. This proves the character-moment part for all even integer exponents. -/
theorem joint_even_moment_eventual {d : ℕ} (f : FinSeq d) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (∫ t, (jointHartley 1 f (curve (N : ℤ) t) *
          (starRingEnd ℂ) (jointHartley 1 f (curve (N : ℤ) t))) ^ k ∂circleInterval) =
      ∫ y, (jointHartley 1 f y * (starRingEnd ℂ) (jointHartley 1 f y)) ^ k ∂freqMeasure d 1 := by
  exact charPoly_eventual_integral (charPoly_pow
    (charPoly_mul (charPoly_joint f) (charPoly_conj (charPoly_joint f))) k)

/-- Uniform approximation on the covering space. For periodic functions this
is the remaining quotient-torus density bridge, not a new axiom. -/
def UniformCharacterApprox {d : ℕ} (F : Frequency d → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : Frequency d → ℂ, CharacterPolynomial d P ∧
    ∀ y, ‖F y - P y‖ ≤ ε

/-- Pass from exact polynomial moments to the desired limiting integral. The
only approximation hypothesis is stated explicitly and still needs discharge. -/
theorem curve_integral_from_uniform_approx {d : ℕ} (F : Frequency d → ℂ)
    (hc : Continuous F) (ha : UniformCharacterApprox F) :
    Tendsto (fun N : ℕ => ∫ t, F (curve (N : ℤ) t) ∂circleInterval) atTop
      (𝓝 (∫ y, F y ∂freqMeasure d 1)) := by
  letI : IsFiniteMeasure circleInterval := ⟨by rw [circleInterval_mass]; exact ENNReal.one_lt_top⟩
  letI : IsFiniteMeasure (freqMeasure d 1) := ⟨by rw [freqMeasure_mass_one]; exact ENNReal.one_lt_top⟩
  have hb : ∃ M : ℝ, ∀ y, ‖F y‖ ≤ M := by
    obtain ⟨P,hP,hclose⟩ := ha 1 (by norm_num)
    obtain ⟨_,M,hM⟩ := charPoly_continuous_bounded hP
    refine ⟨1+M,fun y => ?_⟩
    calc
      ‖F y‖ = ‖(F y-P y)+P y‖ := by rw [sub_add_cancel]
      _ ≤ ‖F y-P y‖+‖P y‖ := norm_add_le _ _
      _ ≤ 1+M := add_le_add (hclose y) (hM y)
  obtain ⟨M,hM⟩ := hb
  have iF : Integrable F (freqMeasure d 1) := Integrable.of_bound hc.aestronglyMeasurable M (Eventually.of_forall hM)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P,hP,hclose⟩ := ha (ε/3) (by positivity)
  obtain ⟨cP,L,hL⟩ := charPoly_continuous_bounded hP
  have iP : Integrable P (freqMeasure d 1) := Integrable.of_bound cP.aestronglyMeasurable L (Eventually.of_forall hL)
  obtain ⟨B,hB⟩ := eventually_atTop.mp (charPoly_eventual_integral hP)
  refine ⟨B,fun N hN => ?_⟩
  have ccurve : Continuous (curve (d := d) (N : ℤ)) := by unfold curve; fun_prop
  have iFc : Integrable (fun t => F (curve (N : ℤ) t)) circleInterval :=
    Integrable.of_bound (hc.comp ccurve).aestronglyMeasurable M (Eventually.of_forall (fun t => hM _))
  have iPc : Integrable (fun t => P (curve (N : ℤ) t)) circleInterval :=
    Integrable.of_bound (cP.comp ccurve).aestronglyMeasurable L (Eventually.of_forall (fun t => hL _))
  have H₁ : ‖(∫ t, F (curve (N : ℤ) t) ∂circleInterval) - (∫ t, P (curve (N : ℤ) t) ∂circleInterval)‖ ≤ ε/3 := by
    rw [← integral_sub iFc iPc]
    simpa [Measure.real, circleInterval_mass] using
      (norm_integral_le_of_norm_le_const (μ := circleInterval) (f := fun t => F (curve (N : ℤ) t)-P (curve (N : ℤ) t))
        (Eventually.of_forall (fun t => hclose _)))
  have H₂ : ‖(∫ y, F y ∂freqMeasure d 1)-(∫ y, P y ∂freqMeasure d 1)‖ ≤ ε/3 := by
    rw [← integral_sub iF iP]
    simpa [Measure.real, freqMeasure_mass_one] using
      (norm_integral_le_of_norm_le_const (μ := freqMeasure d 1) (f := fun y => F y-P y) (Eventually.of_forall hclose))
  rw [dist_eq_norm]
  have E := hB N hN
  rw [E] at H₁
  calc
    _ = ‖((∫ t, F (curve (N : ℤ) t) ∂circleInterval)-(∫ y, P y ∂freqMeasure d 1)) -
       ((∫ y, F y ∂freqMeasure d 1)-(∫ y, P y ∂freqMeasure d 1))‖ := by congr 1; ring
    _ ≤ _ := norm_sub_le _ _
    _ < ε := by linarith

end Hartley
