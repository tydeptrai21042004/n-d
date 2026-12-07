import Hartley.HilbertAgreement
import Hartley.TensorInduction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology InnerProductSpace
namespace Hartley

noncomputable section

attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The probability normalization is used ONLY for the quotient bridge.
The physical L² space and the original transforms retain their h-dependent mass. -/
noncomputable def physicalProbability (d : ℕ) (h : ℝ) : Measure (Frequency d) :=
  ENNReal.ofReal (h^d) • freqMeasure d h

noncomputable def halfInterval : Set ℝ := Ioc (-(1/2 : ℝ)) (1/2)
noncomputable def halfBox (d : ℕ) : Set (Frequency d) := univ.pi (fun _ => halfInterval)
noncomputable def halfMeasure (d : ℕ) : Measure (Frequency d) :=
  Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict halfInterval)

theorem halfMeasure_restrict_candidate (d : ℕ) :
    halfMeasure d = (volume : Measure (Frequency d)).restrict
      (Icc (fun _ => -(1/2 : ℝ)) (fun _ => (1/2 : ℝ))) := by
  have E : (volume : Measure ℝ).restrict halfInterval = volume.restrict (Icc (-(1/2 : ℝ)) (1/2)) := by
    apply Measure.restrict_congr_set
    apply ae_eq_of_subset_of_measure_ge Ioc_subset_Icc_self
    · simp
    · exact measurableSet_Ioc.nullMeasurableSet
    · simp
  simp only [halfMeasure,E]
  rw [← Measure.restrict_pi_pi]
  congr 1
  ext y
  simp [Set.mem_Icc, Pi.le_def]

/-- Scaling by h/(2π) maps the normalized physical box to the unit cube.
The determinant cancels exactly the physical probability density. -/
theorem physical_half_map_candidate (d : ℕ) (h : ℝ) (hh : 0 < h) :
    MeasurePreserving (physicalDilation (d := d) (h/(2*Real.pi)))
      (physicalProbability d h) (halfMeasure d) := by
  let c : ℝ := h/(2*Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  have hm := (physicalDilation_continuous (d := d) c).measurable
  let B : Set (Frequency d) := Icc (fun _ => -(1/2 : ℝ)) (fun _ => (1/2 : ℝ))
  have hb : MeasurableSet B := isClosed_Icc.measurableSet
  have pre : physicalDilation (d := d) c ⁻¹' B = box d h := by
    ext y
    change ((∀ j, -(1/2 : ℝ) ≤ c*y j) ∧ (∀ j, c*y j ≤ 1/2)) ↔
      ((∀ j, -Real.pi/h ≤ y j) ∧ (∀ j, y j ≤ Real.pi/h))
    have e₁ : -(1/2 : ℝ)/c = -Real.pi/h := by dsimp [c]; field_simp [hh.ne', Real.pi_ne_zero]
    have e₂ : (1/2 : ℝ)/c = Real.pi/h := by dsimp [c]; field_simp [hh.ne', Real.pi_ne_zero]
    simp_rw [← e₁, ← e₂, div_le_iff₀ hc, le_div_iff₀ hc, mul_comm c]
  refine ⟨hm, ?_⟩
  rw [halfMeasure_restrict_candidate]
  change Measure.map (physicalDilation (d := d) c) (physicalProbability d h) = volume.restrict B
  unfold physicalProbability freqMeasure
  rw [Measure.map_smul, Measure.map_smul, ← pre, ← Measure.restrict_map hm hb,
    physicalDilation_map_volume c hc, Measure.restrict_smul, ← smul_assoc, ← smul_assoc]
  have E : ENNReal.ofReal (h^d) * ENNReal.ofReal (((2*Real.pi)^d)⁻¹) *
      ENNReal.ofReal ((c^d)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have J : h^d * ((2*Real.pi)^d)⁻¹ * (c^d)⁻¹ = 1 := by
      dsimp [c]; rw [div_pow]; field_simp [hh.ne', Real.pi_ne_zero]
    rw [J, ENNReal.ofReal_one]
  simp [smul_eq_mul, E]

/-- Quotient map and its measurable section on (-1/2,1/2]. -/
noncomputable def quotientHalf {d : ℕ} (x : Frequency d) : UnitAddTorus (Fin d) :=
  fun j => (x j : UnitAddCircle)

noncomputable def sectionHalf {d : ℕ} (z : UnitAddTorus (Fin d)) : Frequency d :=
  fun j => (AddCircle.measurableEquivIoc 1 (-(1/2 : ℝ)) (z j)).val

theorem quotientHalf_preserving_candidate (d : ℕ) :
    MeasurePreserving (quotientHalf (d := d)) (halfMeasure d) (volume : Measure (UnitAddTorus (Fin d))) := by
  have H : MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict halfInterval)
      (volume : Measure UnitAddCircle) := by
    have J := UnitAddCircle.measurePreserving_mk (-(1/2 : ℝ))
    have e : -(1/2 : ℝ) + 1 = 1/2 := by norm_num
    change MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict halfInterval)
      AddCircle.haarAddCircle
    -- Mathlib's quotient lemma uses the standard circle volume, not the
    -- locally installed probability measure. At period one they coincide.
    have hv := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
    simp only [ENNReal.ofReal_one, one_smul] at hv
    rw [e, hv] at J
    simpa only [halfInterval] using J
  exact measurePreserving_pi _ _ (fun _ : Fin d => H)

theorem sectionHalf_measurable_candidate (d : ℕ) : Measurable (sectionHalf (d := d)) := by
  apply measurable_pi_lambda
  intro j
  exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc 1 (-(1/2 : ℝ))).measurable.comp
    (measurable_pi_apply j))

theorem sectionHalf_left_ae_candidate (d : ℕ) :
    (fun x : Frequency d => sectionHalf (quotientHalf x)) =ᵐ[halfMeasure d] id := by
  have H : ∀ᵐ x ∂halfMeasure d, ∀ j, x j ∈ halfInterval := by
    unfold halfMeasure
    have E : Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict halfInterval) =
      (volume : Measure (Frequency d)).restrict (halfBox d) := by
      unfold halfBox
      symm
      exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) _
    rw [E]
    have hm : MeasurableSet (halfBox d) := by
      unfold halfBox
      exact (measurableSet_pi (Set.to_countable univ)).2
        (Or.inl (fun _ _ => measurableSet_Ioc))
    exact (ae_restrict_mem hm).mono
      (fun x hx => by simpa [halfBox, Set.mem_pi] using hx)
  filter_upwards [H] with x hx
  funext j
  have hj : x j ∈ Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ)+1) := by
    rw [show -(1/2 : ℝ)+1 = 1/2 by norm_num]
    exact hx j
  let a : Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ)+1) := ⟨x j,hj⟩
  change ((AddCircle.measurableEquivIoc 1 (-(1/2 : ℝ))) ((a : ℝ) : UnitAddCircle)).val = x j
  exact congrArg Subtype.val ((AddCircle.measurableEquivIoc 1 (-(1/2 : ℝ))).apply_symm_apply a)

noncomputable def physicalQuotient {d : ℕ} (h : ℝ) (y : Frequency d) : UnitAddTorus (Fin d) :=
  quotientHalf (physicalDilation (h/(2*Real.pi)) y)

noncomputable def physicalSection {d : ℕ} (h : ℝ) (z : UnitAddTorus (Fin d)) : Frequency d :=
  physicalDilation (2*Real.pi/h) (sectionHalf z)

theorem physicalQuotient_preserving_candidate (d : ℕ) (h : ℝ) (hh : 0 < h) :
    MeasurePreserving (physicalQuotient (d := d) h) (physicalProbability d h) volume :=
  (quotientHalf_preserving_candidate d).comp (physical_half_map_candidate d h hh)

theorem physicalSection_left_ae_candidate (d : ℕ) (h : ℝ) (hh : 0 < h) :
    (fun y : Frequency d => physicalSection h (physicalQuotient h y)) =ᵐ[physicalProbability d h] id := by
  have H := (physical_half_map_candidate d h hh).quasiMeasurePreserving.ae
    (sectionHalf_left_ae_candidate d)
  filter_upwards [H] with y hy
  funext j
  have e := congrFun hy j
  change (2*Real.pi/h) * sectionHalf (quotientHalf (physicalDilation (h/(2*Real.pi)) y)) j = y j
  rw [e]
  simp only [id, physicalDilation]
  field_simp [hh.ne', Real.pi_ne_zero]

theorem physicalSection_preserving_candidate (d : ℕ) (h : ℝ) (hh : 0 < h) :
    MeasurePreserving (physicalSection (d := d) h) volume (physicalProbability d h) := by
  have hs : Measurable (physicalSection (d := d) h) :=
    (physicalDilation_continuous _).measurable.comp (sectionHalf_measurable_candidate d)
  have hq := physicalQuotient_preserving_candidate d h hh
  refine ⟨hs, ?_⟩
  rw [← hq.map_eq, Measure.map_map hs hq.measurable]
  change Measure.map (fun y => physicalSection h (physicalQuotient h y))
    (physicalProbability d h) = physicalProbability d h
  rw [Measure.map_congr (physicalSection_left_ae_candidate d h hh), Measure.map_id]

/-- The quotient monomial with index -n is exactly the paper's negative-phase kernel. -/
theorem quotient_fourier_kernel_candidate {d : ℕ} (h : ℝ) (n : Lattice d) (y : Frequency d) :
    UnitAddTorus.mFourier (-n) (physicalQuotient h y) =
      unitHilbertKernel .fourier n (physicalDilation h y) := by
  unfold UnitAddTorus.mFourier physicalQuotient quotientHalf unitHilbertKernel fourierKernel phase
  simp only [ContinuousMap.coe_mk, Pi.neg_apply, _root_.fourier_coe_apply, physicalDilation, one_mul,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Int.cast_neg,
    Complex.ofReal_intCast, Complex.ofReal_one, div_one, ← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero] <;>
    push_cast <;> norm_num <;> (first | exact Or.inl True.intro |
      (ring <;> exact Or.inl True.intro))

end

end Hartley
