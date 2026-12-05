import Hartley.ReflectionPower

open scoped ENNReal BigOperators
open MeasureTheory
namespace Hartley

/-- All four reflection maps preserve the full weighted domain. -/
theorem reflection_mem_all_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) (hp : p ≠ 0) (f : Seq d) (hf : SeqMem h p f) :
    SeqMem h p (phi f) ∧ SeqMem h p (phiInv f) ∧
    SeqMem h p (tensorPhi f) ∧ SeqMem h p (tensorPhiInv f) := by
  obtain ⟨H1,H2,H3,H4⟩ := reflection_upper_all_candidate h hh p hp f
  have ht := reflectionBound_finite_candidate p
  have hpow : ∀ k : ℕ, (reflectionBound p)^k ≠ ⊤ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact ENNReal.mul_ne_top ih ht
  have ht' : (reflectionBound p)^d ≠ ⊤ := hpow d
  exact ⟨reflection_mem_of_bound_candidate h p f _ _ ht hf H1,
    reflection_mem_of_bound_candidate h p f _ _ ht hf H2,
    reflection_mem_of_bound_candidate h p f _ _ ht' hf H3,
    reflection_mem_of_bound_candidate h p f _ _ ht' hf H4⟩

/-- Transport the Fourier Young inequality through the exact reflection
representations. The sharpness of the reflection bound is not needed here. -/
theorem reflection_young_bound_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r)
    (f g : Seq d) (hf : SeqMem h p f) (hg : SeqMem h q g) :
    seqNorm h r (convH h f g) ≤ reflectionBound p * reflectionBound q * reflectionBound r *
      (seqNorm h p f * seqNorm h q g) ∧
    seqNorm h r (convHF h f g) ≤ reflectionBound q * reflectionBound r *
      (seqNorm h p f * seqNorm h q g) ∧
    seqNorm h r (convSep h f g) ≤ (reflectionBound p * reflectionBound q * reflectionBound r)^d *
      (seqNorm h p f * seqNorm h q g) := by
  have hp : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.1)
  have hq : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.2.1)
  have hr : r ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.2.2.1)
  obtain ⟨Fp,_,Ft,_⟩ := reflection_mem_all_candidate h hh p hp f hf
  obtain ⟨Gp,_,Gt,_⟩ := reflection_mem_all_candidate h hh q hq g hg
  obtain ⟨Hf,_,Hft,_⟩ := reflection_upper_all_candidate h hh p hp f
  obtain ⟨Hg,_,Hgt,_⟩ := reflection_upper_all_candidate h hh q hq g
  refine ⟨?_,?_,?_⟩
  · rw [joint_transport_full h hh p q r ha f g hf hg]
    change seqNorm h r (phiInv (convF h (phi f) (phi g))) ≤ _
    calc
      _ ≤ reflectionBound r * seqNorm h r (convF h (phi f) (phi g)) :=
        (reflection_upper_all_candidate h hh r hr _).2.1
      _ ≤ reflectionBound r * (seqNorm h p (phi f) * seqNorm h q (phi g)) :=
        mul_le_mul_left' (fourier_young_bound h hh p q r ha _ _ Fp Gp) _
      _ ≤ reflectionBound r * ((reflectionBound p * seqNorm h p f) * (reflectionBound q * seqNorm h q g)) :=
        mul_le_mul_left' (mul_le_mul' Hf Hg) _
      _ = _ := by ac_rfl
  · rw [mixed_transport_full h hh p q r ha f g hf hg]
    change seqNorm h r (phiInv (convF h f (phi g))) ≤ _
    calc
      _ ≤ reflectionBound r * seqNorm h r (convF h f (phi g)) :=
        (reflection_upper_all_candidate h hh r hr _).2.1
      _ ≤ reflectionBound r * (seqNorm h p f * seqNorm h q (phi g)) :=
        mul_le_mul_left' (fourier_young_bound h hh p q r ha _ _ hf Gp) _
      _ ≤ reflectionBound r * (seqNorm h p f * (reflectionBound q * seqNorm h q g)) :=
        mul_le_mul_left' (mul_le_mul_left' Hg _) _
      _ = _ := by ac_rfl
  · unfold convSep
    calc
      _ ≤ (reflectionBound r)^d * seqNorm h r (convF h (tensorPhi f) (tensorPhi g)) :=
        (reflection_upper_all_candidate h hh r hr _).2.2.2
      _ ≤ (reflectionBound r)^d * (seqNorm h p (tensorPhi f) * seqNorm h q (tensorPhi g)) :=
        mul_le_mul_left' (fourier_young_bound h hh p q r ha _ _ Ft Gt) _
      _ ≤ (reflectionBound r)^d * (((reflectionBound p)^d * seqNorm h p f) * ((reflectionBound q)^d * seqNorm h q g)) :=
        mul_le_mul_left' (mul_le_mul' Hft Hgt) _
      _ = _ := by simp only [mul_pow]; ac_rfl

theorem reflection_product_candidate (p q r : ℝ≥0∞) :
    reflectionBound p * reflectionBound q * reflectionBound r = ENNReal.ofReal (Real.rpow 2 (Targets.theta p q r)) := by
  unfold reflectionBound Targets.theta
  rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
    ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
  have E := ENNReal.ofReal_rpow_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))
    (show 0 ≤ |Targets.reciprocal p - 1/2| + |Targets.reciprocal q - 1/2| +
      |Targets.reciprocal r - 1/2| by positivity)
  rw [ENNReal.ofReal_ofNat] at E
  exact E

theorem reflection_mixed_product_candidate (q r : ℝ≥0∞) :
    reflectionBound q * reflectionBound r = ENNReal.ofReal (Real.rpow 2 (|Targets.reciprocal q-1/2|+|Targets.reciprocal r-1/2|)) := by
  unfold reflectionBound
  rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
  have E := ENNReal.ofReal_rpow_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))
    (show 0 ≤ |Targets.reciprocal q - 1/2| + |Targets.reciprocal r - 1/2| by positivity)
  rw [ENNReal.ofReal_ofNat] at E
  exact E

theorem reflection_sep_product_candidate (d : ℕ) (p q r : ℝ≥0∞) :
    (reflectionBound p * reflectionBound q * reflectionBound r)^d =
      ENNReal.ofReal (Real.rpow 2 ((d:ℝ)*Targets.theta p q r)) := by
  rw [reflection_product_candidate]
  have hR : 0 ≤ Real.rpow 2 (Targets.theta p q r) :=
    Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) _
  calc
    _ = ENNReal.ofReal ((Real.rpow 2 (Targets.theta p q r))^d) :=
      (ENNReal.ofReal_pow hR d).symm
    _ = _ := by
      apply congrArg ENNReal.ofReal
      change ((2 : ℝ) ^ Targets.theta p q r)^d =
        (2 : ℝ)^((d : ℝ) * Targets.theta p q r)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
        mul_comm (Targets.theta p q r) (d : ℝ)]

/-- Direct inequalities as printed in thm:conv-H(iii). -/
theorem conv_young_pointwise_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞)
    (ha : Targets.YoungAdmissible p q r) (f g : Seq d) (hf : SeqMem h p f) (hg : SeqMem h q g) :
    seqNorm h r (convH h f g) ≤ min 2 (ENNReal.ofReal (Real.rpow 2 (Targets.theta p q r))) * (seqNorm h p f*seqNorm h q g) ∧
    seqNorm h r (convHF h f g) ≤ min 2 (ENNReal.ofReal (Real.rpow 2 (|Targets.reciprocal q-1/2|+|Targets.reciprocal r-1/2|))) * (seqNorm h p f*seqNorm h q g) ∧
    seqNorm h r (convSep h f g) ≤ ENNReal.ofReal (Real.rpow 2 ((d:ℝ)*Targets.theta p q r)) * (seqNorm h p f*seqNorm h q g) := by
  obtain ⟨H,M,S⟩ := reflection_young_bound_candidate h hh p q r ha f g hf hg
  rw [reflection_product_candidate] at H
  rw [reflection_mixed_product_candidate] at M
  rw [reflection_sep_product_candidate] at S
  obtain ⟨H2,M2⟩ := hartley_young_two h hh p q r ha f g hf hg
  refine ⟨?_,?_,S⟩
  · rcases le_total (2:ℝ≥0∞) (ENNReal.ofReal (Real.rpow 2 (Targets.theta p q r))) with e|e
    · simpa only [min_eq_left e] using H2
    · simpa only [min_eq_right e] using H
  · rcases le_total (2:ℝ≥0∞) (ENNReal.ofReal (Real.rpow 2 (|Targets.reciprocal q-1/2|+|Targets.reciprocal r-1/2|))) with e|e
    · simpa only [min_eq_left e] using M2
    · simpa only [min_eq_right e] using M

theorem convYoung_candidate : Targets.ConvYoung := by
  intro d h p q r hd hh ha
  exact ⟨KFull_le_of_bound _ h hh p q r ha _ (fun f g hf hg => (conv_young_pointwise_candidate h hh p q r ha f g hf hg).1),
    KFull_le_of_bound _ h hh p q r ha _ (fun f g hf hg => (conv_young_pointwise_candidate h hh p q r ha f g hf hg).2.1),
    KFull_le_of_bound _ h hh p q r ha _ (fun f g hf hg => (conv_young_pointwise_candidate h hh p q r ha f g hf hg).2.2)⟩

/-- The third transport identity extends to every admissible Young triple. -/
theorem joint_eq_mixed_phi_full_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞)
    (ha : Targets.YoungAdmissible p q r) (f g : Seq d) (hf : SeqMem h p f) (hg : SeqMem h q g) :
    convH h f g = convHF h (phi f) g := by
  rw [joint_transport_full h hh p q r ha f g hf hg,
    mixed_transport_full h hh p q r ha (phi f) g
      (reflection_mem_all_candidate h hh p (ne_of_gt (zero_lt_one.trans_le ha.1)) f hf).1 hg]
  rfl

/-- The actual direct series, in the original manuscript ordering, converge
absolutely. The separable Fourier series is handled on its transformed inputs. -/
theorem conv_absolute_all_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞)
    (ha : Targets.YoungAdmissible p q r) (f g : Seq d) (hf : SeqMem h p f) (hg : SeqMem h q g)
    (n : Lattice d) :
    Summable (fun m => ‖f m*(g (n-m)+g (m-n)+g (n+m)-g (-n-m))‖) ∧
    Summable (fun m => ‖f m*(g (n-m)+g (n+m)+Complex.I*g (-n-m)-Complex.I*g (m-n))‖) ∧
    Summable (fun m => ‖tensorPhi f m * tensorPhi g (n-m)‖) := by
  have H (j : Fin 4) : Summable (fun m => ‖f m*g (hartleyPreimage j m n)‖) := young_absolute_signed h hh p q r ha f g hf hg n j
  have H0 : Summable (fun m => ‖f m*g (n-m)‖) := by simpa [hartleyPreimage] using H 0
  have H1 : Summable (fun m => ‖f m*g (m-n)‖) := by simpa [hartleyPreimage] using H 1
  have H2 : Summable (fun m => ‖f m*g (n+m)‖) := by simpa [hartleyPreimage] using H 2
  have H3 : Summable (fun m => ‖f m*g (-n-m)‖) := by simpa [hartleyPreimage] using H 3
  refine ⟨?_,?_,?_⟩
  · apply (((H0.add H1).add H2).add H3).of_nonneg_of_le (fun m => norm_nonneg _) 
    intro m
    have E : f m*(g (n-m)+g (m-n)+g (n+m)-g (-n-m)) =
        f m*g (n-m)+f m*g (m-n)+f m*g (n+m)-f m*g (-n-m) := by ring
    rw [E]
    exact (norm_sub_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _)
  · apply (((H0.add H2).add H3).add H1).of_nonneg_of_le (fun m => norm_nonneg _)
    intro m
    have E : f m*(g (n-m)+g (n+m)+Complex.I*g (-n-m)-Complex.I*g (m-n)) =
        f m*g (n-m)+f m*g (n+m)+Complex.I*(f m*g (-n-m))-Complex.I*(f m*g (m-n)) := by ring
    rw [E]
    have T := (norm_sub_le (f m*g (n-m)+f m*g (n+m)+Complex.I*(f m*g (-n-m))) (Complex.I*(f m*g (m-n)))).trans
      (add_le_add_right ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _)
    simpa only [norm_mul,Complex.norm_I,one_mul] using T
  · have S := young_absolute_signed h hh p q r ha (tensorPhi f) (tensorPhi g)
      (reflection_mem_all_candidate h hh p (ne_of_gt (zero_lt_one.trans_le ha.1)) f hf).2.2.1
      (reflection_mem_all_candidate h hh q (ne_of_gt (zero_lt_one.trans_le ha.2.1)) g hg).2.2.1 n (0 : Fin 4)
    simpa [hartleyPreimage] using S

/-- Complete statement of the printed convolution theorem, with the original
factorization and full-domain inequalities and absolute convergence. -/
def Targets.ConvTheoremAll : Prop := Targets.ConvRepresentation ∧ Targets.ConvYoung ∧
  (∀ (d : ℕ) (h : ℝ) (f g : Seq d), 0 < h → SeqMem h 1 f → SeqMem h 1 g →
    SeqMem h 1 (convH h f g) ∧ SeqMem h 1 (convHF h f g) ∧ SeqMem h 1 (convSep h f g)) ∧
  ∀ (d : ℕ) (h : ℝ) (p q r : ℝ≥0∞) (f g : Seq d), 0 < h → Targets.YoungAdmissible p q r →
    SeqMem h p f → SeqMem h q g →
    convH h f g = convHTransport h f g ∧ convHF h f g = convHFTransport h f g ∧
    convH h f g = convHF h (phi f) g ∧
    (∀ n, Summable (fun m => ‖f m*(g (n-m)+g (m-n)+g (n+m)-g (-n-m))‖) ∧
      Summable (fun m => ‖f m*(g (n-m)+g (n+m)+Complex.I*g (-n-m)-Complex.I*g (m-n))‖) ∧
      Summable (fun m => ‖tensorPhi f m*tensorPhi g (n-m)‖)) ∧
    seqNorm h r (convH h f g) ≤ min 2 (ENNReal.ofReal (Real.rpow 2 (Targets.theta p q r))) * (seqNorm h p f*seqNorm h q g) ∧
    seqNorm h r (convHF h f g) ≤ min 2 (ENNReal.ofReal (Real.rpow 2 (|Targets.reciprocal q-1/2|+|Targets.reciprocal r-1/2|))) * (seqNorm h p f*seqNorm h q g) ∧
    seqNorm h r (convSep h f g) ≤ ENNReal.ofReal (Real.rpow 2 ((d:ℝ)*Targets.theta p q r)) * (seqNorm h p f*seqNorm h q g)

theorem convTheoremAll_candidate : Targets.ConvTheoremAll := by
  refine ⟨convRepresentation_candidate,convYoung_candidate,?_,?_⟩
  · intro d h f g hh hf hg
    exact ⟨convH_mem_one h hh f g hf hg,convHF_mem_one h hh f g hf hg,convSep_mem_one h hh f g hf hg⟩
  · intro d h p q r f g hh ha hf hg
    exact ⟨joint_transport_full h hh p q r ha f g hf hg,mixed_transport_full h hh p q r ha f g hf hg,
      joint_eq_mixed_phi_full_candidate h hh p q r ha f g hf hg,conv_absolute_all_candidate h hh p q r ha f g hf hg,
      conv_young_pointwise_candidate h hh p q r ha f g hf hg⟩

example : Targets.ConvTheoremAll := convTheoremAll_candidate

end Hartley
