import Hartley.FiniteExponentCompression
import Hartley.SharpFoundations
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace Hartley

/-- Essential supremum dominates a continuous function at every point of an
open subset of the physical unit box. No point evaluation on a null set is used. -/
theorem freq_top_ge_open {d : ℕ} (F : Frequency d → ℂ) (hc : Continuous F)
    (U : Set (Frequency d)) (hU : IsOpen U) (hsub : U ⊆ box d 1)
    (y : Frequency d) (hy : y ∈ U) :
    ENNReal.ofReal ‖F y‖ ≤ freqNorm 1 ⊤ F := by
  classical
  by_contra! hn
  let V := U ∩ {x | freqNorm 1 ⊤ F < ENNReal.ofReal ‖F x‖}
  have hv : IsOpen V := hU.inter (isOpen_lt continuous_const
    (ENNReal.continuous_ofReal.comp hc.norm))
  have hvy : y ∈ V := ⟨hy,hn⟩
  have hvsub : V ⊆ box d 1 := fun x hx => hsub hx.1
  have hvol : 0 < (volume : Measure (Frequency d)) V := hv.measure_pos volume ⟨y,hvy⟩
  have hpos : 0 < freqMeasure d 1 V := by
    unfold freqMeasure
    rw [Measure.smul_apply, Measure.restrict_apply hv.measurableSet,
      Set.inter_eq_left.mpr hvsub, smul_eq_mul]
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (by positivity), hvol⟩
  have hnull : freqMeasure d 1 {x | freqNorm 1 ⊤ F < ENNReal.ofReal ‖F x‖} = 0 := by
    simpa only [freqNorm, eLpNorm_exponent_top, ofReal_norm_eq_enorm] using
      (meas_eLpNormEssSup_lt (μ := freqMeasure d 1) (f := F))
  have H := measure_mono (μ := freqMeasure d 1) (show V ⊆ {x | freqNorm 1 ⊤ F < ENNReal.ofReal ‖F x‖} from fun x hx => hx.2)
  exact (not_lt_of_ge (le_trans H hnull.le)) hpos

/-- Open coordinate box, used for genuine essential-supremum witnesses. -/
def openUnitBox (d : ℕ) : Set (Frequency d) := ⋂ j : Fin d, (fun y : Frequency d => y j) ⁻¹' Set.Ioo (-Real.pi) Real.pi

theorem openUnitBox_open (d : ℕ) : IsOpen (openUnitBox d) := by
  unfold openUnitBox
  apply isOpen_iInter_of_finite
  intro j
  exact isOpen_Ioo.preimage (continuous_apply j)

theorem openUnitBox_subset (d : ℕ) : openUnitBox d ⊆ box d 1 := by
  intro y hy
  simp only [openUnitBox, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioo] at hy
  exact ⟨fun j => by simpa using (hy j).1.le, fun j => by simpa using (hy j).2.le⟩

theorem quarterPoint_open (d : ℕ) : (fun _ : Fin d => Real.pi/4) ∈ openUnitBox d := by
  simp only [openUnitBox, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioo]
  intro j
  constructor <;> linarith [Real.pi_pos]

theorem cas_quarter_pi : cas (Real.pi/4) = Real.sqrt 2 := by
  rw [cas, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

/-- Delta witness, exact finite support, on the original transform. -/
theorem joint_unit_transform {d : ℕ} (m : Lattice d) (y : Frequency d) :
    jointHartley 1 (Finsupp.single m (1 : ℂ)) y = (cas (phase 1 m y) : ℂ) := by
  classical
  rw [joint_finsupp_partial]
  simp [jointPartial, Finsupp.support_single_ne_zero]

theorem sep_unit_transform {d : ℕ} (m : Lattice d) (y : Frequency d) :
    sepHartley 1 (Finsupp.single m (1 : ℂ)) y = ∏ j, (cas ((m j : ℝ)*y j) : ℂ) := by
  classical
  unfold sepHartley
  simp only [Complex.ofReal_one, one_pow, one_mul]
  rw [tsum_eq_single m]
  · simp
  · intro n hn
    simp [hn]

/-- Direct l1 estimate for the joint kernel, including the full sequence domain. -/
theorem joint_l1_real_bound {d : ℕ} (f : Seq d) (hf : Summable (fun n => ‖f n‖)) (y : Frequency d) :
    ‖jointHartley 1 f y‖ ≤ (∑' n, ‖f n‖) * Real.sqrt 2 := by
  unfold jointHartley
  simp only [Complex.ofReal_one, one_pow, one_mul]
  refine (norm_tsum_le_tsum_norm (joint_absolute 1 f hf y)).trans ?_
  rw [← tsum_mul_right]
  apply Summable.tsum_le_tsum
  · intro n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (cas_abs_bound _) (norm_nonneg _)
  · exact joint_absolute 1 f hf y
  · exact hf.mul_right _

theorem sep_l1_real_bound {d : ℕ} (f : Seq d) (hf : Summable (fun n => ‖f n‖)) (y : Frequency d) :
    ‖sepHartley 1 f y‖ ≤ (∑' n, ‖f n‖) * (Real.sqrt 2)^d := by
  unfold sepHartley
  simp only [Complex.ofReal_one, one_pow, one_mul]
  have hs : Summable (fun n : Lattice d =>
      ‖f n * ∏ j, (cas ((n j : ℝ) * y j) : ℂ)‖) := by
    simpa only [one_mul] using (sep_absolute 1 f hf y)
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  rw [← tsum_mul_right]
  apply Summable.tsum_le_tsum
  · intro n
    rw [norm_mul]
    have hb : ‖∏ j, (cas ((n j : ℝ) * y j) : ℂ)‖ ≤ (Real.sqrt 2)^d := by
      simpa only [one_mul] using (sep_kernel_norm_bound 1 n y)
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  · exact hs
  · exact hf.mul_right _

/-- Upper bound on actual sharp constant for any transform with a pointwise l1 bound. -/
theorem C_one_upper {d : ℕ} (T : Targets.Transform d) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ (f : Seq d), Summable (fun n => ‖f n‖) → ∀ y,
      ‖T 1 f y‖ ≤ (∑' n, ‖f n‖)*M) : Targets.C T 1 1 ≤ ENNReal.ofReal M := by
  unfold Targets.C
  apply iSup_le
  intro f
  have hf : (f.val : Seq d) ≠ 0 := by
    intro E; apply f.property; ext n; exact congrFun E n
  have hm := finsupp_seqMem 1 (by norm_num) 1 one_ne_zero f.val
  have hs := seqMem_one_summable 1 (by norm_num) _ hm
  apply (ENNReal.div_le_iff (seqNorm_ne_zero_of_ne_zero 1 (by norm_num) 1 one_ne_zero _ hf) hm.2.ne).2
  rw [show Targets.conjExp 1 = ⊤ by simp [Targets.conjExp], freqNorm, eLpNorm_exponent_top,
    seqNorm_one_real_sum 1 (by norm_num) _ hs]
  simp only [one_pow, one_mul]
  rw [← ENNReal.ofReal_mul hM, mul_comm M]
  exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (hb _ hs))

/-- Lower bound via a single coefficient, no limiting or interpolation assumption. -/
theorem C_one_delta_lower {d : ℕ} (T : Targets.Transform d) (m : Lattice d)
    (y : Frequency d) (hy : y ∈ openUnitBox d)
    (hc : Continuous (T 1 (Finsupp.single m (1 : ℂ)))) :
    ENNReal.ofReal ‖T 1 (Finsupp.single m (1 : ℂ)) y‖ ≤ Targets.C T 1 1 := by
  let f : FinSeq d := Finsupp.single m 1
  have hf : f ≠ 0 := by
    intro E; have H := congrArg (fun u : FinSeq d => u m) E; simp [f] at H
  have H := le_iSup (fun v : {v : FinSeq d // v ≠ 0} =>
    freqNorm 1 (Targets.conjExp 1) (T 1 v.val) / seqNorm 1 1 v.val) ⟨f,hf⟩
  change freqNorm 1 (Targets.conjExp 1) (T 1 f) / seqNorm 1 1 f ≤ Targets.C T 1 1 at H
  rw [show Targets.conjExp 1 = ⊤ by simp [Targets.conjExp], show seqNorm 1 1 f = 1 from unit_point_norm 1 one_ne_zero m, div_one] at H
  exact (freq_top_ge_open _ hc _ (openUnitBox_open d) (openUnitBox_subset d) y hy).trans H

theorem C_joint_one_unit (d : ℕ) : Targets.C (@jointHartley (d+1)) 1 1 = ENNReal.ofReal (Real.sqrt 2) := by
  apply le_antisymm (C_one_upper _ _ (Real.sqrt_nonneg _) joint_l1_real_bound)
  let m : Lattice (d+1) := fun j => if j = 0 then 1 else 0
  let y : Frequency (d+1) := fun _ => Real.pi/4
  have hc := joint_continuous 1 (by norm_num) (Finsupp.single m (1 : ℂ))
    (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero (Finsupp.single m 1))
  have H := C_one_delta_lower (@jointHartley (d+1)) m y (quarterPoint_open _) hc
  have hp : phase 1 m y = Real.pi/4 := by
    classical
    simp only [phase, one_mul, m, y]
    rw [Finset.sum_eq_single (0 : Fin (d+1))]
    · simp
    · intro j hj hne; simp [hne]
    · simp
  simpa [joint_unit_transform, hp, cas_quarter_pi, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)] using H

theorem C_sep_one_unit (d : ℕ) : Targets.C (@sepHartley d) 1 1 = ENNReal.ofReal ((Real.sqrt 2)^d) := by
  apply le_antisymm (C_one_upper _ _ (pow_nonneg (Real.sqrt_nonneg _) _) sep_l1_real_bound)
  let m : Lattice d := fun _ => 1
  let y : Frequency d := fun _ => Real.pi/4
  have hc := sep_continuous 1 (by norm_num) (Finsupp.single m (1 : ℂ))
    (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero (Finsupp.single m 1))
  have H := C_one_delta_lower (@sepHartley d) m y (quarterPoint_open _) hc
  simpa [sep_unit_transform, m, y, cas_quarter_pi, norm_prod, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)] using H

/-- Full p-range identity of the principal theorem. The endpoint is proved
by a sharp point-mass witness, independently of the infinity compression limit. -/
theorem joint_dimension_all_candidate : Targets.JointDimensionInvariance := by
  intro d h p hd hh hp hp2
  cases d with
  | zero => omega
  | succ d =>
    rcases eq_or_lt_of_le hp with he | hi
    · subst p
      rw [(scaling_candidate (d+1) h 1 (by omega) hh (by norm_num) (by norm_num)).2.1,
        C_joint_one_unit d, C_joint_one_unit 0]
    · exact joint_dimension_interior_candidate d h hh p hi hp2

/-- Exact tensorization at the p=1 endpoint. Interior mixed-norm induction remains. -/
theorem tensorization_one_candidate (d : ℕ) (h : ℝ) (hd : 0 < d) (hh : 0 < h) :
    Targets.C (@sepHartley d) h 1 = (Targets.C (@jointHartley 1) 1 1)^d := by
  rw [(scaling_candidate d h 1 hd hh (by norm_num) (by norm_num)).2.2,
    C_sep_one_unit, C_joint_one_unit 0, ENNReal.ofReal_pow (Real.sqrt_nonneg 2)]

/-- Sharp Fourier endpoint using a zero-frequency point mass. -/
theorem C_fourier_one_unit (d : ℕ) : Targets.C (@fourier d) 1 1 = 1 := by
  apply le_antisymm
  · simpa using C_one_upper (@fourier d) 1 (by norm_num) (fun f hf y => by
      simpa using fourier_l1_bound 1 (by norm_num) f hf y)
  · let m : Lattice d := 0
    let y : Frequency d := fun _ => Real.pi/4
    have hc := fourier_continuous 1 (by norm_num) (Finsupp.single m (1 : ℂ))
      (seqMem_one_summable 1 (by norm_num) _ (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero (Finsupp.single m 1)))
    have H := C_one_delta_lower (@fourier d) m y (quarterPoint_open d) hc
    have E : fourier 1 (Finsupp.single m (1 : ℂ)) y = 1 := by
      classical
      rw [fourier_finsupp_partial]
      simp [fourierPartial, Finsupp.support_single_ne_zero,m,phase,fourierKernel]
    simpa [E] using H

theorem C_fourier_one_candidate (d : ℕ) (h : ℝ) (hd : 0 < d) (hh : 0 < h) :
    Targets.C (@fourier d) h 1 = 1 := by
  rw [(scaling_candidate d h 1 hd hh (by norm_num) (by norm_num)).1, C_fourier_one_unit]

/-- Strict distinction at the endpoint p=1, without assuming interior separation. -/
theorem strict_separation_one_candidate (d : ℕ) (h : ℝ) (hd : 2 ≤ d) (hh : 0 < h) :
    Targets.C (@jointHartley d) h 1 < Targets.C (@sepHartley d) h 1 := by
  rw [joint_dimension_all_candidate d h 1 (by omega) hh (by norm_num) (by norm_num),
      (scaling_candidate d h 1 (by omega) hh (by norm_num) (by norm_num)).2.2,
      C_joint_one_unit 0, C_sep_one_unit]
  have hs : 1 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_nonneg 2]
  have H : Real.sqrt 2 < (Real.sqrt 2)^d := by
    calc
      Real.sqrt 2 < (Real.sqrt 2)^2 := by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), mul_pos (sub_pos.mpr hs) (Real.sqrt_pos.2 (by norm_num : 0 < (2 : ℝ)))]
      _ ≤ _ := pow_le_pow_right₀ hs.le hd
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 H

end Hartley
