import Hartley.Extensions.SharpLocalization
import Hartley.Extensions.EndpointCompletion

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

/-! The two missing infinity-output constants follow from exact finite
bilinear duality, not a second concentration argument. -/

theorem hartley_point_pairing_v56_candidate {d : ℕ} (m : Lattice d) (f g : FinSeq d) :
    convH 1 f g m = ∑ x ∈ f.support, f x * convH 1 (Finsupp.single m (1:ℂ)) g x := by
  classical
  -- Expand only the outer convolution, leaving the point operators intact.
  change ((1:ℂ)^d)/2 * (∑' x, f x * (g (m-x)+g (x-m)+g (m+x)-g (-m-x))) = _
  rw [tsum_eq_sum (s:=f.support) (fun x hx => by simp [Finsupp.notMem_support_iff.mp hx])]
  simp only [one_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [convH_point_left,show x+m=m+x by abel,show -x-m = -m-x by abel]
  ring

/-- Represent the output of a point-input convolution as a genuine finite
sequence. Its conjugate is the exact norming vector of the bilinear pairing. -/
noncomputable def pointOutputV56 {d : ℕ} (m : Lattice d) (g : FinSeq d) : FinSeq d :=
  cut (hartleyOutput ({m}:Finset (Lattice d)) g.support)
    (convH 1 (Finsupp.single m (1:ℂ)) g)

theorem pointOutputV56_apply {d : ℕ} (m : Lattice d) (g : FinSeq d) :
    (pointOutputV56 m g : Seq d) = convH 1 (Finsupp.single m (1:ℂ)) g := by
  classical
  funext z
  unfold pointOutputV56
  rw [cut_apply]
  split_ifs with hz
  · rfl
  · symm
    rw [convH_supported_pair 1 {m} g.support _ _
      (fun x hx => by simp [show x ≠ m by simpa using hx])
      (fun x hx => Finsupp.notMem_support_iff.mp hx) z]
    rw [signedPair_supported _ _ _ _ _ _ hz, mul_zero]

noncomputable def conjugateFinV56 {d : ℕ} (u : FinSeq d) : FinSeq d :=
  cut u.support (fun n => (starRingEnd ℂ) (u n))

theorem conjugateFinV56_apply {d : ℕ} (u : FinSeq d) :
    (conjugateFinV56 u : Seq d) = fun n => (starRingEnd ℂ) (u n) := by
  classical
  funext n
  rw [conjugateFinV56,cut_apply]
  split_ifs with hn
  · rfl
  · simp [Finsupp.notMem_support_iff.mp hn]

theorem conjugateFinV56_support {d : ℕ} (u : FinSeq d) : (conjugateFinV56 u).support = u.support := by
  classical
  ext n
  simp only [Finsupp.mem_support_iff]
  change (conjugateFinV56 u : Seq d) n ≠ 0 ↔ u n ≠ 0
  rw [conjugateFinV56_apply]
  simp

theorem conjugateFinV56_norm {d : ℕ} (u : FinSeq d) :
    seqNorm 1 2 (conjugateFinV56 u) = seqNorm 1 2 u := by
  rw [seqNorm_finite_real u.support _ 2 (by norm_num) (by norm_num)
      (fun n hn => by rw [conjugateFinV56_apply]; simp [Finsupp.notMem_support_iff.mp hn]),
    seqNorm_finite_real u.support _ 2 (by norm_num) (by norm_num) (fun n hn => Finsupp.notMem_support_iff.mp hn)]
  simp [conjugateFinV56_apply]

theorem point_norming_identity_v56_candidate {d : ℕ} (m : Lattice d) (g : FinSeq d) :
    ENNReal.ofReal ‖convH 1 (conjugateFinV56 (pointOutputV56 m g)) g m‖ =
      seqNorm 1 2 (pointOutputV56 m g) * seqNorm 1 2 (pointOutputV56 m g) := by
  let u := pointOutputV56 m g
  rw [hartley_point_pairing_v56_candidate,conjugateFinV56_support]
  have E : (∑ x ∈ u.support, conjugateFinV56 u x * convH 1 (Finsupp.single m (1:ℂ)) g x) =
      ((∑ x ∈ u.support, ‖u x‖^2 : ℝ):ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro x hx
    change (conjugateFinV56 u : Seq d) x * _ = _
    rw [conjugateFinV56_apply,← pointOutputV56_apply m g,mul_comm,Complex.mul_conj,← Complex.sq_norm]
  rw [E,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun x _ => sq_nonneg _))]
  rw [seqNorm_finite_real u.support _ 2 (by norm_num) (by norm_num) (fun n hn => Finsupp.notMem_support_iff.mp hn)]
  simp only [ENNReal.toReal_ofNat,one_div]
  rw [show (2:ℝ)⁻¹ = (1:ℝ)/2 by norm_num,← Real.sqrt_eq_rpow]
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hp (x : Lattice d) : ‖u x‖ ^ (2:ℝ) = ‖u x‖ ^ (2:ℕ) :=
    Real.rpow_natCast ‖u x‖ 2
  simp_rw [hp]
  have hs : 0 ≤ ∑ x ∈ u.support, ‖u x‖ ^ (2:ℕ) :=
    Finset.sum_nonneg (fun x _ => sq_nonneg _)
  exact congrArg ENNReal.ofReal (Real.mul_self_sqrt hs).symm

/-- The same norming vector bounds both optimal infinity-output constants.
For HF apply Phi to the first factor, preserving its l2 norm exactly. -/
theorem point_duality_bounds_v56_candidate {d : ℕ} (m : Lattice d) (g : FinSeq d) (hg : g ≠ 0) :
    seqNorm 1 2 (pointOutputV56 m g) / seqNorm 1 2 g ≤ Targets.K (@convH d) 1 2 2 ⊤ ∧
    seqNorm 1 2 (pointOutputV56 m g) / seqNorm 1 2 g ≤ Targets.K (@convHF d) 1 2 2 ⊤ := by
  classical
  let u := pointOutputV56 m g
  let f := conjugateFinV56 u
  by_cases hu : u = 0
  · have E : pointOutputV56 m g = 0 := hu
    simp [E,seqNorm]
  have hf : f ≠ 0 := by
    intro H
    apply hu
    ext n
    have J := congrArg (fun w : FinSeq d => w n) H
    change (conjugateFinV56 u : Seq d) n = 0 at J
    simpa [conjugateFinV56_apply] using J
  let v := mixFinsuppCandidate (fun n : Lattice d => -n) (fun n => neg_neg n) f
  have hvE : (v : Seq d) = phi f := mixFinsupp_apply_candidate _ _ _
  have hv : v ≠ 0 := by
    intro H
    apply hf
    ext n
    have E : phi (f : Seq d) = 0 := by rw [← hvE,H]; rfl
    have J := congrArg phiInv E
    rw [phi_inverse] at J
    have Z : phiInv (0:Seq d) = 0 := by funext k; simp [phiInv,unmix]
    rw [Z] at J
    exact congrFun J n
  have hfN : seqNorm 1 2 f = seqNorm 1 2 u := conjugateFinV56_norm u
  have hvN : seqNorm 1 2 v = seqNorm 1 2 u := by
    rw [hvE,phi_seqNorm_two 1 (by norm_num),hfN]
  have hfg : convH 1 f g = convHF 1 v g := by
    rw [hvE]
    exact joint_eq_mixed_phi_full_candidate 1 (by norm_num) 2 2 ⊤ (by
      norm_num [Targets.YoungAdmissible]
      calc
        (2:ℝ≥0∞)⁻¹ + 2⁻¹ = 2 * 2⁻¹ := by rw [two_mul]
        _ = 1 := by
          rw [← div_eq_mul_inv]
          exact ENNReal.div_self (by norm_num) (by simp)) f g
      (finsupp_seqMem 1 (by norm_num) 2 (by norm_num) f) (finsupp_seqMem 1 (by norm_num) 2 (by norm_num) g)
  have hUn : (u : Seq d) ≠ 0 := fun H => hu (Finsupp.ext (congrFun H))
  have h0 := seqNorm_ne_zero_of_ne_zero 1 (by norm_num) 2 (by norm_num) (u:Seq d) hUn
  have ht := (finsupp_seqMem 1 (by norm_num) 2 (by norm_num) u).2.ne
  have hval : seqNorm 1 2 u * seqNorm 1 2 u ≤ seqNorm 1 ⊤ (convH 1 f g) := by
    rw [← point_norming_identity_v56_candidate m g,lattice_norm_top 1 (by norm_num),ofReal_norm_eq_enorm]
    exact le_iSup (fun n : Lattice d => ‖convH 1 f g n‖ₑ) m
  have J := K_ge_pair (@convH d) 1 2 2 ⊤ f g hf hg
  have L := K_ge_pair (@convHF d) 1 2 2 ⊤ v g hv hg
  rw [hfN] at J
  rw [hvN,← hfg] at L
  have cancel : (seqNorm 1 2 u * seqNorm 1 2 u) / (seqNorm 1 2 u * seqNorm 1 2 g) = seqNorm 1 2 u / seqNorm 1 2 g := by
    rw [mul_comm (seqNorm 1 2 u) (seqNorm 1 2 g)]
    exact ENNReal.mul_div_mul_right _ _ h0 ht
  have hg0 := seqNorm_ne_zero_of_ne_zero 1 (by norm_num) 2 (by norm_num) (g : Seq d)
    (fun E => hg (Finsupp.ext (congrFun E)))
  have hgT := (finsupp_seqMem 1 (by norm_num) 2 (by norm_num) g).2
  have hden0 : seqNorm 1 2 u * seqNorm 1 2 g ≠ 0 := mul_ne_zero h0 hg0
  have hdenT : seqNorm 1 2 u * seqNorm 1 2 g ≠ ⊤ :=
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr ht) hgT).ne
  constructor
  · rw [← cancel]
    exact (ENNReal.div_le_iff hden0 hdenT).mpr
      (hval.trans ((ENNReal.div_le_iff hden0 hdenT).mp J))
  · rw [← cancel]
    exact (ENNReal.div_le_iff hden0 hdenT).mpr
      (hval.trans ((ENNReal.div_le_iff hden0 hdenT).mp L))

/-- All eleven exact endpoint constants, assembled without an extra sharpness
assumption. Equality classifications are separate manuscript clauses. -/
theorem sharp_infinity_output_v56_candidate {d : ℕ} (hd : 0 < d) (h : ℝ) (hh : 0 < h) :
    Targets.K (@convH d) h 2 2 ⊤ = ENNReal.ofReal (Real.sqrt 2) ∧
    Targets.K (@convHF d) h 2 2 ⊤ = ENNReal.ofReal (Real.sqrt 2) := by
  have ha : Targets.YoungAdmissible 2 2 ⊤ := by
    norm_num [Targets.YoungAdmissible]
    calc
      (2:ℝ≥0∞)⁻¹ + 2⁻¹ = 2 * 2⁻¹ := by rw [two_mul]
      _ = 1 := by
        rw [← div_eq_mul_inv]
        exact ENNReal.div_self (by norm_num) (by simp)
  rw [K_weight_invariant _ h hh 2 2 ⊤ ha (convH_scale h),K_weight_invariant _ h hh 2 2 ⊤ ha (convHF_scale h)]
  -- Keep the two endpoint inequalities separately: each uses its own signed coefficient.
  have UH := (hyConvolution_candidate d 1 2 2 ⊤ hd (by norm_num) ha le_rfl le_rfl (by simp)).2
  have UM := (hyConvolution_candidate d 1 2 2 ⊤ hd (by norm_num) ha le_rfl le_rfl (by simp)).1
  rw [signed_KFull_eq_K _ hartleyCoeff 1 (by norm_num) 2 2 ⊤ ha (convH_eq_signed 1)] at UH
  rw [signed_KFull_eq_K _ mixedCoeff 1 (by norm_num) 2 2 ⊤ ha (convHF_eq_signed 1)] at UM
  have UM' : Targets.K (@convHF d) 1 2 2 ⊤ ≤ ENNReal.ofReal (Real.sqrt 2) := by
    have H : Targets.K (@convHF d) 1 2 2 ⊤ ≤ ENNReal.ofReal (2 ^ (1 - (2:ℝ)⁻¹)) := by
      simpa [Targets.reciprocal] using UM
    rw [show 1 - (2:ℝ)⁻¹ = (2:ℝ)⁻¹ by norm_num] at H
    simpa [Real.sqrt_eq_rpow,one_div] using H
  -- The L2 multiplier norm for one fixed point mass is sqrt(2), as shown
  -- in V55. The following local duality theorem relates that fixed operator
  -- to the two full pair suprema, avoiding any unproved existence of an extremizer.
  have lower (B : Targets.Product d) (H : ∀ m (g : FinSeq d), g ≠ 0 →
      seqNorm 1 2 (pointOutputV56 m g) / seqNorm 1 2 g ≤ Targets.K B 1 2 2 ⊤) :
      ENNReal.ofReal (Real.sqrt 2) ≤ Targets.K B 1 2 2 ⊤ := by
    -- A finite sum of point operators bounds the full (1,2,2) bilinear norm.
    let C := Targets.K B 1 2 2 ⊤
    have Hpoint (m : Lattice d) (g : FinSeq d) : seqNorm 1 2 (convH 1 (Finsupp.single m (1:ℂ)) g) ≤ C * seqNorm 1 2 g := by
      by_cases hg : g = 0
      · subst g
        have Z : convH 1 (Finsupp.single m (1:ℂ)) (0:Seq d) = 0 := by
          funext n
          rw [convH_point_left]
          simp
        change seqNorm 1 2 (convH 1 (Finsupp.single m (1:ℂ)) (0:Seq d)) ≤ C * seqNorm 1 2 (0:Seq d)
        rw [Z]
        simp [seqNorm]
      have h0 := seqNorm_ne_zero_of_ne_zero 1 (by norm_num) 2 (by norm_num) (g:Seq d)
        (fun E => hg (Finsupp.ext (congrFun E)))
      have ht := (finsupp_seqMem 1 (by norm_num) 2 (by norm_num) g).2.ne
      have J := H m g hg
      rw [pointOutputV56_apply] at J
      exact (ENNReal.div_le_iff h0 ht).mp J
    have Hpair (f g : FinSeq d) : seqNorm 1 2 (convH 1 f g) ≤ C * (seqNorm 1 1 f * seqNorm 1 2 g) := by
      have E : convH 1 f g = ∑ m ∈ f.support, f m • convH 1 (Finsupp.single m (1:ℂ)) g := by
        funext n
        change ((1:ℂ)^d)/2 * (∑' x, f x * (g (n-x)+g (x-n)+g (n+x)-g (-n-x))) = _
        rw [tsum_eq_sum (s:=f.support) (fun x hx => by simp [Finsupp.notMem_support_iff.mp hx])]
        simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        rw [convH_point_left]
        ring
      rw [E]
      refine (seqNorm_finset_sum_bound_candidate 1 2 (by norm_num) f.support
        (fun m => f m • convH 1 (Finsupp.single m (1:ℂ)) g)).trans ?_
      calc
        _ ≤ ∑ m ∈ f.support, ‖f m‖ₑ * (C*seqNorm 1 2 g) := by
          apply Finset.sum_le_sum
          intro m hm
          change seqNorm 1 2 (fun n => f m * convH 1 (Finsupp.single m (1:ℂ)) g n) ≤ _
          rw [seqNorm_scalar]
          exact mul_le_mul_left' (Hpoint m g) _
        _ = _ := by
          rw [← Finset.sum_mul]
          have E1 : seqNorm 1 1 f = ∑ m ∈ f.support, ‖f m‖ₑ := by
            rw [seqNorm_finite_real f.support _ 1 one_ne_zero ENNReal.one_ne_top (fun n hn => Finsupp.notMem_support_iff.mp hn)]
            simp only [ENNReal.toReal_one,Real.rpow_one,div_one]
            rw [ofReal_sum_nonnegative _ _ (fun n => norm_nonneg _)]
            simp
          rw [E1]; ac_rfl
    have Hsup : Targets.K (@convH d) 1 1 2 2 ≤ C := by
      unfold Targets.K
      apply iSup_le; intro f; apply iSup_le; intro g
      have hf := seqNorm_ne_zero_of_ne_zero 1 (by norm_num) 1 one_ne_zero (f.val:Seq d)
        (fun E => f.property (Finsupp.ext (congrFun E)))
      have hg := seqNorm_ne_zero_of_ne_zero 1 (by norm_num) 2 (by norm_num) (g.val:Seq d)
        (fun E => g.property (Finsupp.ext (congrFun E)))
      apply (ENNReal.div_le_iff (mul_ne_zero hf hg) (ne_of_lt (ENNReal.mul_lt_top
        (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero f.val).2
        (finsupp_seqMem 1 (by norm_num) 2 (by norm_num) g.val).2))).mpr
      exact Hpair f.val g.val
    rw [(sharp_l2_output_v55_candidate hd 1 (by norm_num)).1] at Hsup
    exact Hsup
  exact ⟨le_antisymm UH (lower _ (fun m g hg => (point_duality_bounds_v56_candidate m g hg).1)),
    le_antisymm UM' (lower _ (fun m g hg => (point_duality_bounds_v56_candidate m g hg).2))⟩

theorem sharpEndpoints_v56_candidate : Targets.SharpEndpoints := by
  intro d h hd hh
  obtain ⟨A,B,C,D,E,F⟩ := sharp_endpoint_subset_v39_candidate hd h hh
  obtain ⟨G,H,I⟩ := sharp_l2_output_v55_candidate hd h hh
  obtain ⟨J,K⟩ := sharp_infinity_output_v56_candidate hd h hh
  exact ⟨A,B,C,D,E,G,F,H,I,J,K⟩

end Hartley
