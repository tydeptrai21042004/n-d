import Hartley.YoungExponentRegion

open scoped ENNReal BigOperators
open MeasureTheory
namespace Hartley

/-- The norm of a nonzero point after mixing. The physical weight is
restored separately, so the same witnesses work for all h>0. -/
noncomputable def spreadWitness {d : ℕ} (m : Lattice d) (u v : ℂ) : FinSeq d :=
  Finsupp.single m u + Finsupp.single (-m) v

theorem spreadWitness_apply_candidate {d : ℕ} (m n : Lattice d) (u v : ℂ) :
    spreadWitness m u v n = (if m=n then u else 0)+(if -m=n then v else 0) := by
  classical
  simp [spreadWitness,Finsupp.single_apply]

theorem spreadWitness_nonzero_candidate {d : ℕ} (m : Lattice d) (hm : m ≠ -m) (u v : ℂ)
    (hu : u ≠ 0) : (spreadWitness m u v : Seq d) ≠ 0 := by
  intro E
  have H := congrFun E m
  exact hu (by simpa [spreadWitness_apply_candidate,Ne.symm hm] using H)

theorem phi_point_candidate {d : ℕ} (m : Lattice d) :
    phi (Finsupp.single m (1:ℂ)) = (spreadWitness m a b : Seq d) := by
  classical
  funext n
  have E : m = -n ↔ -m=n := by constructor <;> intro h <;> simpa using congrArg Neg.neg h
  simp [phi,mix,spreadWitness_apply_candidate,Finsupp.single_apply,E,mul_ite]

theorem phiInv_point_candidate {d : ℕ} (m : Lattice d) :
    phiInv (Finsupp.single m (1:ℂ)) = (spreadWitness m b a : Seq d) := by
  classical
  funext n
  have E : m = -n ↔ -m=n := by constructor <;> intro h <;> simpa using congrArg Neg.neg h
  simp [phiInv,unmix,spreadWitness_apply_candidate,Finsupp.single_apply,E,mul_ite]

/-- Exact modulus of a,b in power form. -/
theorem coeff_norm_rpow_candidate : ‖a‖ = (2:ℝ)^(-(1/2):ℝ) ∧ ‖b‖ = (2:ℝ)^(-(1/2):ℝ) := by
  have E : Real.sqrt 2/2 = (2:ℝ)^(-(1/2):ℝ) := by
    rw [Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)),← Real.sqrt_eq_rpow]
    have h := Real.sqrt_pos.2 (by norm_num : 0 < (2:ℝ))
    field_simp [h.ne']
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
  exact ⟨reflection_coeff_norm_candidate.1.trans E,reflection_coeff_norm_candidate.2.trans E⟩

noncomputable def spreadNorm (p : ℝ≥0∞) : ℝ≥0∞ := (2:ℝ≥0∞)^(Targets.reciprocal p-1/2)

theorem spread_norm_finite_candidate {d : ℕ} (m : Lattice d) (hm : m ≠ -m) (u v : ℂ)
    (hu : ‖u‖ = (2:ℝ)^(-(1/2):ℝ)) (hv : ‖v‖ = (2:ℝ)^(-(1/2):ℝ))
    (p : ℝ≥0∞) (hp : p ≠ 0) (ht : p ≠ ⊤) :
    seqNorm 1 p (spreadWitness m u v) = spreadNorm p := by
  classical
  rw [seqNorm_finite_real {m,-m} _ p hp ht (fun n hn => by
    have H : n ≠ m ∧ n ≠ -m := by simpa using hn
    simp [spreadWitness_apply_candidate,Ne.symm H.1,Ne.symm H.2])]
  have hmem : m ∉ ({-m} : Finset (Lattice d)) := by
    simpa only [Finset.mem_singleton] using hm
  rw [Finset.sum_insert hmem, Finset.sum_singleton]
  rw [show spreadWitness m u v m = u by simp [spreadWitness_apply_candidate,Ne.symm hm],
      show spreadWitness m u v (-m) = v by simp [spreadWitness_apply_candidate,hm],hu,hv]
  have P := ENNReal.toReal_pos hp ht
  have E : ((2:ℝ)^(-(1/2):ℝ))^p.toReal + ((2:ℝ)^(-(1/2):ℝ))^p.toReal = (2:ℝ)^(1-p.toReal/2) := by
    calc
      _ = 2*((2:ℝ)^(-(1/2):ℝ))^p.toReal := by ring
      _ = (2:ℝ)^(1:ℝ) * (2:ℝ)^(-(1/2)*p.toReal) := by
        rw [Real.rpow_one,← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
      _ = _ := by rw [← Real.rpow_add (by norm_num : 0 < (2:ℝ))]; congr 1; ring

  rw [E,← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
  have E' : (1-p.toReal/2)*(1/p.toReal) = Targets.reciprocal p-1/2 := by
    simp only [Targets.reciprocal, ENNReal.toReal_inv, one_div]
    calc
      _ = p.toReal⁻¹ - (p.toReal * p.toReal⁻¹) * (2 : ℝ)⁻¹ := by ring
      _ = _ := by rw [mul_inv_cancel₀ P.ne', one_mul]
  rw [E']
  unfold spreadNorm
  have H := ENNReal.ofReal_rpow_of_pos
    (p := Targets.reciprocal p - 1/2) (by norm_num : 0 < (2 : ℝ))
  rw [ENNReal.ofReal_ofNat] at H
  exact H.symm

/-- Infinity norm of the spread is its common nonzero coefficient modulus. -/
theorem spread_norm_top_candidate {d : ℕ} (m : Lattice d) (hm : m ≠ -m) (u v : ℂ)
    (hu : ‖u‖ = (2:ℝ)^(-(1/2):ℝ)) (hv : ‖v‖ = (2:ℝ)^(-(1/2):ℝ)) :
    seqNorm 1 ⊤ (spreadWitness m u v) = spreadNorm ⊤ := by
  classical
  have E : spreadNorm ⊤ = ENNReal.ofReal ((2:ℝ)^(-(1/2):ℝ)) := by
    unfold spreadNorm Targets.reciprocal
    simp only [ENNReal.inv_top,ENNReal.toReal_zero,zero_sub]
    have H := ENNReal.ofReal_rpow_of_pos
      (p := -(1/2 : ℝ)) (by norm_num : 0 < (2 : ℝ))
    rw [ENNReal.ofReal_ofNat] at H
    exact H
  have hmu : spreadWitness m u v m = u := by
    rw [spreadWitness_apply_candidate, if_pos rfl, if_neg hm.symm, add_zero]
  have hmv : spreadWitness m u v (-m) = v := by
    rw [spreadWitness_apply_candidate, if_neg hm, if_pos rfl, zero_add]
  have hNu : ‖spreadWitness m u v m‖ₑ = ENNReal.ofReal ((2:ℝ)^(-(1/2):ℝ)) := by
    rw [hmu, ← ofReal_norm_eq_enorm, hu]
  have hNv : ‖spreadWitness m u v (-m)‖ₑ = ENNReal.ofReal ((2:ℝ)^(-(1/2):ℝ)) := by
    rw [hmv, ← ofReal_norm_eq_enorm, hv]
  rw [E,lattice_norm_top 1 (by norm_num)]
  apply le_antisymm
  · apply iSup_le
    intro n
    change ‖spreadWitness m u v n‖ₑ ≤ ENNReal.ofReal ((2:ℝ)^(-(1/2):ℝ))
    by_cases h1 : n=m
    · rw [h1, hNu]
    · by_cases h2 : n = -m
      · rw [h2, hNv]
      · have h1' : m ≠ n := Ne.symm h1
        have h2' : -m ≠ n := Ne.symm h2
        have hz : spreadWitness m u v n = 0 := by
          rw [spreadWitness_apply_candidate, if_neg h1', if_neg h2', zero_add]
        rw [hz, enorm_zero]
        exact zero_le _
  · have H : ‖spreadWitness m u v m‖ₑ ≤
        ⨆ n : Lattice d, ‖spreadWitness m u v n‖ₑ :=
      le_iSup (fun n : Lattice d => ‖spreadWitness m u v n‖ₑ) m
    rw [hNu] at H
    exact H

theorem spread_norm_all_candidate {d : ℕ} (m : Lattice d) (hm : m ≠ -m) (u v : ℂ)
    (hu : ‖u‖ = (2:ℝ)^(-(1/2):ℝ)) (hv : ‖v‖ = (2:ℝ)^(-(1/2):ℝ))
    (p : ℝ≥0∞) (hp : p ≠ 0) : seqNorm 1 p (spreadWitness m u v) = spreadNorm p := by
  by_cases ht : p=⊤
  · subst p; exact spread_norm_top_candidate m hm u v hu hv
  · exact spread_norm_finite_candidate m hm u v hu hv p hp ht

/-- Witness for the supremum of an actual weighted operator. -/
theorem phiNorm_ge_witness_candidate {d : ℕ} (A : Seq d → Seq d) (h : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) (hp : p ≠ 0) (f : FinSeq d) (hf : (f:Seq d) ≠ 0)
    (B : ℝ≥0∞) (H : seqNorm h p (A f) = B*seqNorm h p f) : B ≤ Targets.PhiNorm A h p := by
  let u : {f : Seq d // f ≠ 0 ∧ SeqMem h p f} := ⟨f,hf,finsupp_seqMem h hh p hp f⟩
  have L := le_iSup (fun f : {f : Seq d // f ≠ 0 ∧ SeqMem h p f} => seqNorm h p (A f.val)/seqNorm h p f.val) u
  change seqNorm h p (A f)/seqNorm h p f ≤ _ at L
  rw [H,ENNReal.mul_div_cancel_right (seqNorm_ne_zero_of_ne_zero h hh p hp f hf) u.property.2.2.ne] at L
  exact L

/-- Both joint reflection operator norms, with explicit attaining witnesses
at each exponent. No approximation or finite-grid assumption is used. -/
theorem joint_reflection_sharp_candidate (d : ℕ) (hd : 0 < d) (h : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    Targets.PhiNorm (@phi d) h p = reflectionBound p ∧
    Targets.PhiNorm (@phiInv d) h p = reflectionBound p := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  let m : Lattice d := fun _ => 1
  have hm : m ≠ -m := by
    intro E
    have H := congrFun E (⟨0,hd⟩ : Fin d)
    norm_num [m] at H
  let P : FinSeq d := Finsupp.single m 1
  let A : FinSeq d := spreadWitness m a b
  let B : FinSeq d := spreadWitness m b a
  have hP : (P:Seq d) ≠ 0 := by
    intro E
    have H := congrFun E m
    simp [P] at H
  have ha : a ≠ 0 := by intro E; have H := congrArg Complex.re E; norm_num [a] at H
  have hb : b ≠ 0 := by intro E; have H := congrArg Complex.re E; norm_num [b] at H
  have hA : (A:Seq d) ≠ 0 := spreadWitness_nonzero_candidate m hm a b ha
  have hB : (B:Seq d) ≠ 0 := spreadWitness_nonzero_candidate m hm b a hb
  have PA : phi (P:Seq d) = A := phi_point_candidate m
  have PB : phiInv (P:Seq d) = B := phiInv_point_candidate m
  have AP : phiInv (A:Seq d) = P := by rw [← PA,phi_inverse]
  have BP : phi (B:Seq d) = P := by rw [← PB,phi_inverse']
  let w : ℝ≥0∞ := (ENNReal.ofReal (h^d))^(Targets.reciprocal p)
  have NP : seqNorm h p P = w := by rw [seqNorm_weight h hh,unit_point_norm p hp0]; simp [w]
  have NA : seqNorm h p A = w*spreadNorm p := by
    rw [seqNorm_weight h hh,spread_norm_all_candidate m hm a b coeff_norm_rpow_candidate.1 coeff_norm_rpow_candidate.2 p hp0]
  have NB : seqNorm h p B = w*spreadNorm p := by
    rw [seqNorm_weight h hh,spread_norm_all_candidate m hm b a coeff_norm_rpow_candidate.2 coeff_norm_rpow_candidate.1 p hp0]
  have U := phiNorm_upper_candidate (@phi d) h hh p hp0 (reflectionBound p)
    (fun f => (reflection_upper_all_candidate h hh p hp0 f).1)
  have V := phiNorm_upper_candidate (@phiInv d) h hh p hp0 (reflectionBound p)
    (fun f => (reflection_upper_all_candidate h hh p hp0 f).2.1)
  refine ⟨le_antisymm U ?_,le_antisymm V ?_⟩ <;>
    by_cases hp2 : p ≤ 2
  · have T := reciprocal_antitone_candidate hp0 hp2
    have E : Targets.reciprocal 2 = 1/2 := by norm_num [Targets.reciprocal]
    rw [E] at T
    have H : reflectionBound p = spreadNorm p := by
      unfold reflectionBound spreadNorm
      rw [abs_of_nonneg (sub_nonneg.mpr T)]
    apply phiNorm_ge_witness_candidate (@phi d) h hh p hp0 P hP
    rw [PA,NA,NP,H,mul_comm]
  · have T := reciprocal_antitone_candidate (by norm_num : (2:ℝ≥0∞) ≠ 0) (le_of_lt (lt_of_not_ge hp2))
    have E : Targets.reciprocal 2 = 1/2 := by norm_num [Targets.reciprocal]
    rw [E] at T
    have H : reflectionBound p*spreadNorm p = 1 := by
      unfold reflectionBound spreadNorm
      rw [abs_of_nonpos (sub_nonpos.mpr T),← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
      rw [neg_add_cancel,ENNReal.rpow_zero]
    apply phiNorm_ge_witness_candidate (@phi d) h hh p hp0 B hB
    rw [BP,NP,NB,show reflectionBound p*(w*spreadNorm p)=w*(reflectionBound p*spreadNorm p) by ac_rfl,H,mul_one]
  · have T := reciprocal_antitone_candidate hp0 hp2
    have E : Targets.reciprocal 2 = 1/2 := by norm_num [Targets.reciprocal]
    rw [E] at T
    have H : reflectionBound p = spreadNorm p := by
      unfold reflectionBound spreadNorm
      rw [abs_of_nonneg (sub_nonneg.mpr T)]
    apply phiNorm_ge_witness_candidate (@phiInv d) h hh p hp0 P hP
    rw [PB,NB,NP,H,mul_comm]
  · have T := reciprocal_antitone_candidate (by norm_num : (2:ℝ≥0∞) ≠ 0) (le_of_lt (lt_of_not_ge hp2))
    have E : Targets.reciprocal 2 = 1/2 := by norm_num [Targets.reciprocal]
    rw [E] at T
    have H : reflectionBound p*spreadNorm p = 1 := by
      unfold reflectionBound spreadNorm
      rw [abs_of_nonpos (sub_nonpos.mpr T),← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
      rw [neg_add_cancel,ENNReal.rpow_zero]
    apply phiNorm_ge_witness_candidate (@phiInv d) h hh p hp0 A hA
    rw [AP,NP,NA,show reflectionBound p*(w*spreadNorm p)=w*(reflectionBound p*spreadNorm p) by ac_rfl,H,mul_one]

end Hartley
