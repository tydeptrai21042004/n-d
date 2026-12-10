import Hartley.Extensions.StrictMultiplierV73

open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Hartley

/-- Strict (1,2,2) bound on the actual finite lattice. -/
theorem joint_strict_122_v73_candidate {d : ℕ} (f g : FinSeq d) (hf : f ≠ 0) (hg : g ≠ 0) :
    seqNorm 1 2 (convH 1 f g) < ENNReal.ofReal (Real.sqrt 2) * seqNorm 1 1 f * seqNorm 1 2 g := by
  have f1 := finsupp_seqMem 1 (by norm_num) 1 one_ne_zero f
  have g1 := finsupp_seqMem 1 (by norm_num) 1 one_ne_zero g
  have g2 := finsupp_seqMem 1 (by norm_num) 2 (by norm_num) g
  have fs := seqMem_one_summable 1 (by norm_num) _ f1
  let M := Real.sqrt 2 * ∑ n ∈ f.support, ‖f n‖
  have hsum : (∑' n, ‖f n‖) = ∑ n ∈ f.support, ‖f n‖ :=
    tsum_eq_sum (fun n hn => by simp [Finsupp.notMem_support_iff.mp hn])
  have bA (y : Frequency d) : ‖jointHartley 1 f y‖ ≤ M := by
    simpa [M,hsum,mul_comm] using joint_l1_real_bound f fs y
  have sA : ∀ᵐ y ∂freqMeasure d 1, ‖jointHartley 1 f y‖ < M := joint_finite_ae_strict_v73_candidate f hf
  have hM : 0 < M := by
    obtain ⟨n,hn⟩ := Finsupp.support_nonempty_iff.mpr hf
    apply mul_pos (Real.sqrt_pos.2 (by norm_num))
    exact (norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hn)).trans_le
      (Finset.single_le_sum (fun k _ => norm_nonneg (f k)) hn)
  obtain ⟨hc,N,bG⟩ := charPoly_continuous_bounded (charPoly_joint g)
  have hgN : freqNorm 1 2 (jointHartley 1 g) ≠ 0 := by
    rw [joint_finite_l2_candidate]
    exact seqNorm_ne_zero_of_ne_zero 1 (by norm_num) 2 (by norm_num) g (fun E => hg (Finsupp.ext (congrFun E)))
  have H := strict_multiplier_v73_candidate (jointHartley 1 f) (jointHartley 1 g)
    (joint_continuous 1 (by norm_num) f f1) hc M N hM ((norm_nonneg _).trans (bG 0)) bA bG sA hgN
  have E : ENNReal.ofReal M = ENNReal.ofReal (Real.sqrt 2) * seqNorm 1 1 f := by
    rw [seqNorm_one_real_sum 1 (by norm_num) f fs,hsum]
    simp only [one_pow,one_mul,M]
    exact ENNReal.ofReal_mul (Real.sqrt_nonneg _)
  rw [E,joint_finite_l2_candidate] at H
  rw [joint_convolution_L2_norm_v52_candidate 1 (by norm_num) f g f1 g2]
  have A : hilbertTransform .joint 1 (by norm_num) g =ᵐ[freqMeasure d 1] jointHartley 1 g := by
    rw [hilbertTransform_of_mem _ _ _ _ g2,← physicalSeries_joint]
    exact weightedSynthesis_absolute_agreement_candidate .joint 1 (by norm_num) g g1 g2
  have B : (fun y => jointHartley 1 f y * hilbertTransform .joint 1 (by norm_num) g y) =ᵐ[freqMeasure d 1]
      (fun y => jointHartley 1 f y * jointHartley 1 g y) := by
    filter_upwards [A] with y hy; rw [hy]
  rw [show freqNorm 1 2 _ = freqNorm 1 2 (fun y => jointHartley 1 f y * jointHartley 1 g y) from eLpNorm_congr_ae B]
  exact H

/-- Strict joint (2,1,2) is the same result by actual commutativity. -/
theorem joint_strict_212_v73_candidate {d : ℕ} (f g : FinSeq d) (hf : f ≠ 0) (hg : g ≠ 0) :
    seqNorm 1 2 (convH 1 f g) < ENNReal.ofReal (Real.sqrt 2) * seqNorm 1 2 f * seqNorm 1 1 g := by
  rw [convH_comm_actual 1 (by norm_num) f g
    (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero f) (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero g)]
  simpa [mul_assoc,mul_comm,mul_left_comm] using joint_strict_122_v73_candidate g f hg hf

/-- A finite output has its supremum at a lattice point, hence the strict
point estimate is not lost when taking an infinite supremum. -/
theorem joint_strict_22top_v73_candidate {d : ℕ} (f g : FinSeq d) (hf : f ≠ 0) (hg : g ≠ 0) :
    seqNorm 1 ⊤ (convH 1 f g) < ENNReal.ofReal (Real.sqrt 2) * seqNorm 1 2 f * seqNorm 1 2 g := by
  classical
  let s := insert (0 : Lattice d) (hartleyOutput f.support g.support)
  have hs : s.Nonempty := ⟨0, by simp [s]⟩
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image s (fun n => ‖convH 1 f g n‖ₑ) hs
  have H : seqNorm 1 ⊤ (convH 1 f g) ≤ ‖convH 1 f g m‖ₑ := by
    rw [lattice_norm_top 1 (by norm_num)]
    apply iSup_le; intro n
    by_cases hn : n ∈ s
    · exact hmax n hn
    · have hn' : n ∉ hartleyOutput f.support g.support := fun E => hn (Finset.mem_insert_of_mem E)
      rw [convH_supported_pair 1 f.support g.support _ _
        (fun x hx => Finsupp.notMem_support_iff.mp hx) (fun x hx => Finsupp.notMem_support_iff.mp hx),
        signedPair_supported _ _ _ _ _ _ hn',mul_zero]
      simp
  apply H.trans_lt
  rw [← ofReal_norm_eq_enorm,hartley_point_pairing_v56_candidate]
  apply (finite_pair_holder_v51_candidate f.support f (convH 1 (Finsupp.single m (1:ℂ)) g) 2 2 (by
    calc
      (2:ℝ≥0∞)⁻¹ + 2⁻¹ = 2 * 2⁻¹ := by rw [two_mul]
      _ = 1 := by
        rw [← div_eq_mul_inv]
        exact ENNReal.div_self (by norm_num) (by simp))).trans_lt
  have hp : (Finsupp.single m (1:ℂ) : FinSeq d) ≠ 0 := by
    intro E; have K := congrArg (fun u : FinSeq d => u m) E; simp at K
  have J := joint_strict_122_v73_candidate (Finsupp.single m (1:ℂ)) g hp hg
  rw [unit_point_norm 1 one_ne_zero, mul_one] at J
  have hf0 := seqNorm_ne_zero_of_ne_zero 1 (by norm_num) 2 (by norm_num) f (fun E => hf (Finsupp.ext (congrFun E)))
  have hft := (finsupp_seqMem 1 (by norm_num) 2 (by norm_num) f).2.ne
  have P := ENNReal.mul_lt_mul_left' hf0 hft J
  simpa [mul_assoc,mul_comm,mul_left_comm] using P

/-- Pull the mixed first input back through Phi, preserving its l2 norm and
finite support. This supplies both remaining mixed strict endpoints. -/
theorem mixed_strict_endpoints_v73_candidate {d : ℕ} (f g : FinSeq d) (hf : f ≠ 0) (hg : g ≠ 0) :
    seqNorm 1 2 (convHF 1 f g) < ENNReal.ofReal (Real.sqrt 2) * seqNorm 1 2 f * seqNorm 1 1 g ∧
    seqNorm 1 ⊤ (convHF 1 f g) < ENNReal.ofReal (Real.sqrt 2) * seqNorm 1 2 f * seqNorm 1 2 g := by
  let u := unmixFinsuppCandidate Neg.neg neg_neg f
  have Eu : (u : Seq d) = phiInv f := unmixFinsupp_apply_candidate _ _ _
  have Ep : phi u = (f : Seq d) := by rw [Eu,phi_inverse']
  have hu : u ≠ 0 := by
    intro E
    apply hf
    ext n
    have J := congrFun Ep n
    simpa [E,phi,mix] using J.symm
  have hn : seqNorm 1 2 u = seqNorm 1 2 f := by rw [Eu,phiInv_seqNorm_two 1 (by norm_num)]
  have E : convH 1 u g = convHF 1 f g := by
    have J := joint_eq_mixed_phi_full_candidate 1 (by norm_num) 2 2 ⊤ (by
          norm_num [Targets.YoungAdmissible]
          calc
            (2:ℝ≥0∞)⁻¹ + 2⁻¹ = 2 * 2⁻¹ := by rw [two_mul]
            _ = 1 := by
              rw [← div_eq_mul_inv]
              exact ENNReal.div_self (by norm_num) (by simp)) u g
      (finsupp_seqMem 1 (by norm_num) 2 (by norm_num) u) (finsupp_seqMem 1 (by norm_num) 2 (by norm_num) g)
    simpa only [Ep] using J
  rw [← E,← hn]
  exact ⟨joint_strict_212_v73_candidate u g hu hg,joint_strict_22top_v73_candidate u g hu hg⟩

/-- Strict endpoint bounds survive the precise physical lattice scaling. -/
theorem strict_young_weight_v73_candidate {d : ℕ} (B : Targets.Product d)
    (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r)
    (hB : ∀ f g, B h f g = fun n => (h:ℂ)^d * B 1 f g n)
    (f g : Seq d) (C : ℝ≥0∞)
    (H : seqNorm 1 r (B 1 f g) < C * seqNorm 1 p f * seqNorm 1 q g) :
    seqNorm h r (B h f g) < C * seqNorm h p f * seqNorm h q g := by
  let w := ENNReal.ofReal (h^d)
  have hw : w ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hh d))
  have ht : w ≠ ⊤ := ENNReal.ofReal_ne_top
  have hn : ‖(h:ℂ)^d‖ₑ = w := by
    rw [← ofReal_norm_eq_enorm,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  have E : w ^ Targets.reciprocal p * w ^ Targets.reciprocal q = w ^ Targets.reciprocal r * w := by
    rw [← ENNReal.rpow_add _ _ hw ht,young_reciprocal_relation p q r ha,add_comm (1:ℝ),ENNReal.rpow_add _ _ hw ht,ENNReal.rpow_one]
  have hW0 : w ^ Targets.reciprocal r * w ≠ 0 := mul_ne_zero
    (ne_of_gt (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hw) ht)) hw
  have hWt : w ^ Targets.reciprocal r * w ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ht) ht
  have J := ENNReal.mul_lt_mul_left' hW0 hWt H
  rw [seqNorm_weight h hh r,hB,seqNorm_scalar,hn,seqNorm_weight h hh p,seqNorm_weight h hh q]
  change w ^ Targets.reciprocal r * (w * seqNorm 1 r (B 1 f g)) < _
  calc
    _ = (w ^ Targets.reciprocal r * w) * seqNorm 1 r (B 1 f g) := by ac_rfl
    _ < (w ^ Targets.reciprocal r * w) * (C * seqNorm 1 p f * seqNorm 1 q g) := J
    _ = _ := by rw [← E]; ac_rfl

/-- All five nonattainment clauses of the printed HY-convolution proposition,
for every positive lattice spacing and all nonzero finite inputs. -/
theorem hy_nonattainment_v73_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f g : FinSeq d) (hf : f ≠ 0) (hg : g ≠ 0) :
    seqNorm h 2 (convH h f g) < ENNReal.ofReal (Real.sqrt 2) * seqNorm h 1 f * seqNorm h 2 g ∧
    seqNorm h 2 (convH h f g) < ENNReal.ofReal (Real.sqrt 2) * seqNorm h 2 f * seqNorm h 1 g ∧
    seqNorm h ⊤ (convH h f g) < ENNReal.ofReal (Real.sqrt 2) * seqNorm h 2 f * seqNorm h 2 g ∧
    seqNorm h 2 (convHF h f g) < ENNReal.ofReal (Real.sqrt 2) * seqNorm h 2 f * seqNorm h 1 g ∧
    seqNorm h ⊤ (convHF h f g) < ENNReal.ofReal (Real.sqrt 2) * seqNorm h 2 f * seqNorm h 2 g := by
  exact ⟨strict_young_weight_v73_candidate (@convH d) h hh 1 2 2 (by norm_num [Targets.YoungAdmissible]) (convH_scale h) f g _ (joint_strict_122_v73_candidate f g hf hg),
    strict_young_weight_v73_candidate (@convH d) h hh 2 1 2 (by norm_num [Targets.YoungAdmissible] <;> exact add_comm _ _) (convH_scale h) f g _ (joint_strict_212_v73_candidate f g hf hg),
    strict_young_weight_v73_candidate (@convH d) h hh 2 2 ⊤ (by
          norm_num [Targets.YoungAdmissible]
          calc
            (2:ℝ≥0∞)⁻¹ + 2⁻¹ = 2 * 2⁻¹ := by rw [two_mul]
            _ = 1 := by
              rw [← div_eq_mul_inv]
              exact ENNReal.div_self (by norm_num) (by simp)) (convH_scale h) f g _ (joint_strict_22top_v73_candidate f g hf hg),
    strict_young_weight_v73_candidate (@convHF d) h hh 2 1 2 (by norm_num [Targets.YoungAdmissible] <;> exact add_comm _ _) (convHF_scale h) f g _ (mixed_strict_endpoints_v73_candidate f g hf hg).1,
    strict_young_weight_v73_candidate (@convHF d) h hh 2 2 ⊤ (by
          norm_num [Targets.YoungAdmissible]
          calc
            (2:ℝ≥0∞)⁻¹ + 2⁻¹ = 2 * 2⁻¹ := by rw [two_mul]
            _ = 1 := by
              rw [← div_eq_mul_inv]
              exact ENNReal.div_self (by norm_num) (by simp)) (convHF_scale h) f g _ (mixed_strict_endpoints_v73_candidate f g hf hg).2⟩

/-- Finite-support sharp constants are bounded by the full-space constants. -/
theorem K_finite_le_full_v73_candidate {d : ℕ} (B : Targets.Product d)
    (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r) :
    Targets.K B h p q r ≤ Targets.KFull B h p q r := by
  unfold Targets.K Targets.KFull
  apply iSup_le; intro f
  apply iSup_le; intro g
  let F : {u : Seq d // u ≠ 0 ∧ SeqMem h p u} := ⟨f.val,
    fun E => f.property (Finsupp.ext (congrFun E)),
    finsupp_seqMem h hh p (ne_of_gt (zero_lt_one.trans_le ha.1)) f.val⟩
  let G : {u : Seq d // u ≠ 0 ∧ SeqMem h q u} := ⟨g.val,
    fun E => g.property (Finsupp.ext (congrFun E)),
    finsupp_seqMem h hh q (ne_of_gt (zero_lt_one.trans_le ha.2.1)) g.val⟩
  exact le_iSup_of_le F (le_iSup_of_le G le_rfl)

/-- Combined source candidate for the printed HY-convolution proposition:
pointwise full-space upper bounds, finite-support constant bounds, exact
endpoint constants, and nonattainment of all five sqrt(2) endpoints.
The admissible output exponent here is the manuscript's r-prime. -/
theorem hyConvolutionAll_v73_candidate :
    Targets.HYConvolution ∧ Targets.SharpEndpoints ∧
    (∀ (d : ℕ) (h : ℝ) (p q r : ℝ≥0∞), 0 < h →
      Targets.YoungAdmissible p q r → p ≤ 2 → q ≤ 2 → 2 ≤ r →
      (∀ (f g : Seq d), SeqMem h p f → SeqMem h q g →
        seqNorm h r (convHF h f g) ≤ ENNReal.ofReal (Real.rpow 2 (1-Targets.reciprocal p))*(seqNorm h p f*seqNorm h q g) ∧
        seqNorm h r (convH h f g) ≤ ENNReal.ofReal (Real.sqrt 2)*(seqNorm h p f*seqNorm h q g)) ∧
      1 ≤ Targets.K (@convHF d) h p q r ∧
      Targets.K (@convHF d) h p q r ≤ ENNReal.ofReal (Real.rpow 2 (1-Targets.reciprocal p))) ∧
    (∀ (d : ℕ) (h : ℝ), 0 < h → ∀ (f g : FinSeq d), f ≠ 0 → g ≠ 0 →
      seqNorm h 2 (convH h f g) < ENNReal.ofReal (Real.sqrt 2) * seqNorm h 1 f * seqNorm h 2 g ∧
      seqNorm h 2 (convH h f g) < ENNReal.ofReal (Real.sqrt 2) * seqNorm h 2 f * seqNorm h 1 g ∧
      seqNorm h ⊤ (convH h f g) < ENNReal.ofReal (Real.sqrt 2) * seqNorm h 2 f * seqNorm h 2 g ∧
      seqNorm h 2 (convHF h f g) < ENNReal.ofReal (Real.sqrt 2) * seqNorm h 2 f * seqNorm h 1 g ∧
      seqNorm h ⊤ (convHF h f g) < ENNReal.ofReal (Real.sqrt 2) * seqNorm h 2 f * seqNorm h 2 g) := by
  refine ⟨hyConvolution_candidate,sharpEndpoints_v56_candidate,?_,?_⟩
  · intro d h p q r hh ha hp hq hr
    have H := hy_convolution_pointwise_candidate (d:=d) h hh p q r ha hp hq hr
    refine ⟨H,(K_H_HF_lower_one (d:=d) h hh p q r ha).2,?_⟩
    exact (K_finite_le_full_v73_candidate (@convHF d) h hh p q r ha).trans
      (KFull_le_of_bound _ h hh p q r ha _ (fun f g hf hg => (H f g hf hg).1))
  · intro d h hh f g hf hg
    exact hy_nonattainment_v73_candidate h hh f g hf hg

end Hartley
