import Hartley.InterpolationMatrix
import Hartley.YoungExponentRegion

open MeasureTheory Filter Complex.HadamardThreeLines
open scoped BigOperators ENNReal
namespace Hartley

/-! V51: the low-output-exponent portion of the interpolated Young bound.
Use a finite three-lines argument on the actual signed convolution, with
one boundary (1,1,1) and the other boundary on r=2. No cited one-dimensional
inequality is inserted as a hypothesis. -/

noncomputable def affineProfile (P A B : ℝ) (x z : ℂ) : ℂ :=
  if x = 0 then 0 else x / (‖x‖ : ℂ) *
    (‖x‖ : ℂ) ^ ((P : ℂ) * ((A : ℂ)*(1-z)+(B : ℂ)*z))

theorem affineProfile_zero_v51_candidate (P A B : ℝ) (z : ℂ) :
    affineProfile P A B 0 z = 0 := by simp [affineProfile]

theorem affineProfile_diff_v51_candidate (P A B : ℝ) (x : ℂ) :
    Differentiable ℂ (affineProfile P A B x) := by
  by_cases hx : x=0
  · have E : affineProfile P A B x = (fun _ : ℂ => (0 : ℂ)) := by
      funext z
      simp [affineProfile, hx]
    rw [E]
    exact differentiable_const _
  · have hnorm : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
    have E : affineProfile P A B x = (fun z : ℂ => x / (‖x‖ : ℂ) *
        (‖x‖ : ℂ) ^ ((P : ℂ) * ((A : ℂ)*(1-z)+(B : ℂ)*z))) := by
      funext z
      exact if_neg hx
    rw [E]
    have H : Differentiable ℂ (fun z : ℂ =>
        (‖x‖ : ℂ) ^ ((P : ℂ) * ((A : ℂ)*(1-z)+(B : ℂ)*z))) := by
      apply Differentiable.const_cpow
      · fun_prop
      · exact Or.inl hnorm
    exact H.const_mul _

theorem affineProfile_norm_v51_candidate (P A B : ℝ) (x z : ℂ) (hx : x ≠ 0) :
    ‖affineProfile P A B x z‖ = ‖x‖^(P*(A*(1-z.re)+B*z.re)) := by
  have hn := norm_pos_iff.mpr hx
  rw [affineProfile,if_neg hx,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hn,div_self hn.ne',one_mul,Complex.norm_cpow_eq_rpow_re_of_pos hn]
  congr 1
  simp [Complex.mul_re,Complex.sub_re]

theorem affineProfile_center_v51_candidate (P A B θ : ℝ)
    (he : P*(A*(1-θ)+B*θ)=1) (x : ℂ) : affineProfile P A B x (θ:ℂ)=x := by
  by_cases hx : x=0
  · simp [affineProfile,hx]
  · have E : (P:ℂ)*((A:ℂ)*(1-(θ:ℂ))+(B:ℂ)*(θ:ℂ))=1 := by exact_mod_cast he
    rw [affineProfile,if_neg hx,E,Complex.cpow_one,div_mul_cancel₀]
    exact_mod_cast norm_ne_zero_iff.mpr hx

theorem affineProfile_bound_v51_candidate (P A B : ℝ) (hP : 0 < P)
    (hA : A ∈ Set.Icc (0:ℝ) 1) (hB : B ∈ Set.Icc (0:ℝ) 1)
    (x z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) :
    ‖affineProfile P A B x z‖ ≤ max 1 (‖x‖^P) := by
  by_cases hx : x=0
  · simp [affineProfile,hx]
  change 0 ≤ z.re ∧ z.re ≤ 1 at hz
  rw [affineProfile_norm_v51_candidate P A B x z hx]
  have h0 : 0 ≤ A*(1-z.re)+B*z.re := add_nonneg (mul_nonneg hA.1 (by linarith [hz.2])) (mul_nonneg hB.1 hz.1)
  have h1 : A*(1-z.re)+B*z.re ≤ 1 := by
    calc
      _ ≤ 1*(1-z.re)+1*z.re := add_le_add (mul_le_mul_of_nonneg_right hA.2 (by linarith [hz.2])) (mul_le_mul_of_nonneg_right hB.2 hz.1)
      _ = 1 := by ring
  by_cases H : ‖x‖ ≤ 1
  · exact (Real.rpow_le_one (norm_nonneg _) H (mul_nonneg hP.le h0)).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge H) (by nlinarith [mul_nonneg hP.le (sub_nonneg.mpr h1)])).trans (le_max_right _ _)

/-- Boundary normalization in the actual counting norm, including the
infinite exponent (reciprocal zero). The zero input coordinates stay zero. -/
theorem affineProfile_boundary_v51_candidate {d : ℕ} (s : Finset (Lattice d)) (f : Seq d)
    (P A B : ℝ) (hP : 0 < P) (hs : ∀ n ∉ s, f n=0)
    (hn : ∑ n ∈ s, ‖f n‖^P = 1) (z : ℂ) (e : ℝ≥0∞)
    (he : 1 ≤ e) (hre : A*(1-z.re)+B*z.re = Targets.reciprocal e) :
    seqNorm 1 e (fun n => affineProfile P A B (f n) z) ≤ 1 := by
  have supp : ∀ n ∉ s, affineProfile P A B (f n) z=0 := by
    intro n hn; simp [hs n hn,affineProfile]
  have he0 : e ≠ 0 := ne_of_gt (zero_lt_one.trans_le he)
  by_cases ht : e=⊤
  · subst e
    rw [lattice_norm_top 1 (by norm_num)]
    apply iSup_le
    intro n
    by_cases hf : f n=0
    · simp [affineProfile,hf]
    · rw [← ofReal_norm_eq_enorm,affineProfile_norm_v51_candidate _ _ _ _ _ hf,hre]
      simp [Targets.reciprocal,Real.rpow_zero]
  · have ep := ENNReal.toReal_pos he0 ht
    have ee : Targets.reciprocal e * e.toReal=1 := by
      simp [Targets.reciprocal,ENNReal.toReal_inv,ep.ne']
    have poweq (n : Lattice d) : ‖affineProfile P A B (f n) z‖^e.toReal=‖f n‖^P := by
      by_cases hf : f n=0
      · simp [affineProfile,hf,Real.zero_rpow ep.ne',Real.zero_rpow hP.ne']
      · rw [affineProfile_norm_v51_candidate _ _ _ _ _ hf,hre,← Real.rpow_mul (norm_nonneg _)]
        congr 1
        rw [mul_assoc,ee,mul_one]
    rw [seqNorm_finite_real s _ e he0 ht supp]
    simp_rw [poweq]
    rw [hn,Real.one_rpow,ENNReal.ofReal_one]

/-- Pairing with a finite test function is bounded by the actual sequence
norms. This works at infinity as well as with finite dual exponents. -/
theorem finite_pair_holder_v51_candidate {d : ℕ} (s : Finset (Lattice d)) (f g : Seq d)
    (r e : ℝ≥0∞) (he : r⁻¹+e⁻¹=1) :
    ENNReal.ofReal ‖∑ n ∈ s, f n*g n‖ ≤ seqNorm 1 r f * seqNorm 1 e g := by
  letI : ENNReal.HolderConjugate r e := ⟨by simpa using he⟩
  have H := eLpNorm_smul_le_mul_eLpNorm (p:=r) (q:=e) (r:=(1:ℝ≥0∞))
    (count_aeStronglyMeasurable g) (count_aeStronglyMeasurable f)
  have J : ENNReal.ofReal (∑ n ∈ s, ‖f n*g n‖) ≤ eLpNorm (fun n => f n*g n) 1 Measure.count := by
    rw [count_norm_formula _ 1 one_ne_zero ENNReal.one_ne_top (count_aeStronglyMeasurable _)]
    simp only [ENNReal.toReal_one,one_div,inv_one,ENNReal.rpow_one]
    rw [ofReal_sum_nonnegative _ _ (fun n => norm_nonneg _)]
    simpa only [ofReal_norm_eq_enorm] using (ENNReal.sum_le_tsum s : (∑ n ∈ s, ‖f n*g n‖ₑ) ≤ ∑' n, ‖f n*g n‖ₑ)
  rw [seqNorm_one_count,seqNorm_one_count]
  exact (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans (J.trans (by simpa only [Pi.smul_apply,smul_eq_mul] using H))

/-- A normalized finite three-lines inequality for the actual Hartley
product. The two boundary exponent triples are explicit and verified by
existing Young bounds; the output pairing is finite, hence entire. -/
theorem hartley_normalized_strip_v51_candidate {d : ℕ} (_hd : 0 < d)
    (s t u : Finset (Lattice d)) (f g v : Seq d)
    (P Q S θ : ℝ) (p₁ q₁ : ℝ≥0∞)
    (hP : 0 < P) (hQ : 0 < Q) (hS : 0 < S) (hθ : θ ∈ Set.Icc (0:ℝ) 1)
    (ha : Targets.YoungAdmissible p₁ q₁ 2) (hp₁ : p₁ ≤ 2) (hq₁ : q₁ ≤ 2)
    (cp : P*(1*(1-θ)+Targets.reciprocal p₁*θ)=1)
    (cq : Q*(1*(1-θ)+Targets.reciprocal q₁*θ)=1)
    (cs : S*(0*(1-θ)+(1/2)*θ)=1)
    (fs : ∀ n ∉ s, f n=0) (gs : ∀ n ∉ t, g n=0) (vs : ∀ n ∉ u, v n=0)
    (fn : ∑ n ∈ s, ‖f n‖^P=1) (gn : ∑ n ∈ t, ‖g n‖^Q=1) (vn : ∑ n ∈ u, ‖v n‖^S=1) :
    ‖∑ n ∈ u, convH 1 f g n * v n‖ ≤ (2:ℝ)^(1-θ)*(Real.sqrt 2)^θ := by
  classical
  let A := Targets.reciprocal p₁
  let B := Targets.reciprocal q₁
  let F : ℂ → Seq d := fun z n => affineProfile P 1 A (f n) z
  let G : ℂ → Seq d := fun z n => affineProfile Q 1 B (g n) z
  let V : ℂ → Seq d := fun z n => affineProfile S 0 (1/2) (v n) z
  let L : ℂ → ℂ := fun z => ∑ n ∈ u, convH 1 (F z) (G z) n * V z n
  have fS (z : ℂ) : ∀ n ∉ s, F z n=0 := by intro n hn; simp [F,fs n hn,affineProfile]
  have gS (z : ℂ) : ∀ n ∉ t, G z n=0 := by intro n hn; simp [G,gs n hn,affineProfile]
  have vS (z : ℂ) : ∀ n ∉ u, V z n=0 := by intro n hn; simp [V,vs n hn,affineProfile]
  have aI : A ∈ Set.Icc (0:ℝ) 1 := ⟨ENNReal.toReal_nonneg,by
    dsimp [A]; have H := reciprocal_antitone_candidate (one_ne_zero : (1:ℝ≥0∞)≠0) ha.1
    simpa [Targets.reciprocal] using H⟩
  have bI : B ∈ Set.Icc (0:ℝ) 1 := ⟨ENNReal.toReal_nonneg,by
    dsimp [B]; have H := reciprocal_antitone_candidate (one_ne_zero : (1:ℝ≥0∞)≠0) ha.2.1
    simpa [Targets.reciprocal] using H⟩
  have pair (z : ℂ) (n : Lattice d) : convH 1 (F z) (G z) n =
      signedPair s t id hartleyLoc hartleyCoeff (F z) (G z) n := by
    simpa using convH_supported_pair 1 s t (F z) (G z) (fS z) (gS z) n
  have E : L = fun z => ∑ n ∈ u, (∑ x ∈ s, ∑ y ∈ t,
      F z x*G z y*(∑ j, if hartleyLoc j x y=n then hartleyCoeff j else 0))*V z n := by
    funext z; unfold L; simp_rw [pair,signedPair,id_eq]
  have hdiff : Differentiable ℂ L := by
    let T (n x y : Lattice d) : ℂ → ℂ := fun z =>
      F z x * G z y * (∑ j, if hartleyLoc j x y=n then hartleyCoeff j else 0)
    have hT (n x y : Lattice d) : Differentiable ℂ (T n x y) :=
      ((affineProfile_diff_v51_candidate P 1 A (f x)).mul
        (affineProfile_diff_v51_candidate Q 1 B (g y))).mul_const _
    have hrow (n x : Lattice d) : Differentiable ℂ (∑ y ∈ t, T n x y) := by
      apply Differentiable.sum
      intro y _
      exact hT n x y
    have hinner (n : Lattice d) : Differentiable ℂ (∑ x ∈ s, ∑ y ∈ t, T n x y) := by
      apply Differentiable.sum
      intro x _
      exact hrow n x
    let U (n : Lattice d) : ℂ → ℂ :=
      (∑ x ∈ s, ∑ y ∈ t, T n x y) * (fun z => V z n)
    have hU (n : Lattice d) : Differentiable ℂ (U n) :=
      (hinner n).mul (affineProfile_diff_v51_candidate S 0 (1/2) (v n))
    have hsum : Differentiable ℂ (∑ n ∈ u, U n) := by
      apply Differentiable.sum
      intro n _
      exact hU n
    have EL : L = ∑ n ∈ u, U n := by
      rw [E]
      funext z
      simp only [U, T, Finset.sum_apply, Pi.mul_apply]
    rw [EL]
    exact hsum
  have hBdd : BddAbove ((norm ∘ L) '' verticalClosedStrip 0 1) := by
    refine ⟨∑ n ∈ u, (∑ x ∈ s, ∑ y ∈ t, max 1 (‖f x‖^P)*max 1 (‖g y‖^Q)*
      ‖∑ j, if hartleyLoc j x y=n then hartleyCoeff j else 0‖)*max 1 (‖v n‖^S),?_⟩
    rintro a ⟨z,hz,rfl⟩
    change ‖L z‖ ≤ _
    rw [E]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum; intro n hn
    rw [norm_mul]
    gcongr
    · apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum; intro x hx
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum; intro y hy
      simp only [norm_mul]
      gcongr
      · exact affineProfile_bound_v51_candidate P 1 A hP (by norm_num) aI _ _ hz
      · exact affineProfile_bound_v51_candidate Q 1 B hQ (by norm_num) bI _ _ hz
    · exact affineProfile_bound_v51_candidate S 0 (1/2) hS (by norm_num) (by norm_num) _ _ hz
  have mem (w : Seq d) (e : ℝ≥0∞) (hn : seqNorm 1 e w ≤ 1) : SeqMem 1 e w :=
    ⟨(measurable_of_countable w).aestronglyMeasurable,hn.trans_lt ENNReal.one_lt_top⟩
  have hL : ∀ z ∈ Complex.re ⁻¹' ({0}:Set ℝ), ‖L z‖ ≤ 2 := by
    intro z hz; change z.re=0 at hz
    have fN : seqNorm 1 1 (F z) ≤ 1 := affineProfile_boundary_v51_candidate s f P 1 A hP fs fn z 1 le_rfl (by simp [hz,Targets.reciprocal])
    have gN : seqNorm 1 1 (G z) ≤ 1 := affineProfile_boundary_v51_candidate t g Q 1 B hQ gs gn z 1 le_rfl (by simp [hz,Targets.reciprocal])
    have vN : seqNorm 1 ⊤ (V z) ≤ 1 := affineProfile_boundary_v51_candidate u v S 0 (1/2) hS vs vn z ⊤ le_top (by simp [hz,Targets.reciprocal])
    have H := (hartley_young_two 1 (by norm_num) 1 1 1 young_one_one_one (F z) (G z) (mem _ _ fN) (mem _ _ gN)).1
    have J := finite_pair_holder_v51_candidate u (convH 1 (F z) (G z)) (V z) 1 ⊤ (by simp)
    have K : ENNReal.ofReal ‖L z‖ ≤ ENNReal.ofReal 2 := by
      change ENNReal.ofReal ‖∑ n ∈ u, convH 1 (F z) (G z) n*V z n‖ ≤ _
      exact J.trans (by calc
        _ ≤ (2*(seqNorm 1 1 (F z)*seqNorm 1 1 (G z)))*seqNorm 1 ⊤ (V z) := mul_le_mul_right' H _
        _ ≤ 2*(1*1)*1 := by gcongr
        _ = ENNReal.ofReal 2 := by norm_num)
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 K
  have half : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2 : ℝ) := by
    have E := ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at E
    simpa only [one_div] using E.symm
  have halfsum : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
    rw [half, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)]
    rw [show (1/2 : ℝ) + 1/2 = 1 by norm_num, ENNReal.ofReal_one]
  have hR : ∀ z ∈ Complex.re ⁻¹' ({1}:Set ℝ), ‖L z‖ ≤ Real.sqrt 2 := by
    intro z hz; change z.re=1 at hz
    have fN : seqNorm 1 p₁ (F z) ≤ 1 := affineProfile_boundary_v51_candidate s f P 1 A hP fs fn z p₁ ha.1 (by simp [hz,A])
    have gN : seqNorm 1 q₁ (G z) ≤ 1 := affineProfile_boundary_v51_candidate t g Q 1 B hQ gs gn z q₁ ha.2.1 (by simp [hz,B])
    have vN : seqNorm 1 2 (V z) ≤ 1 := affineProfile_boundary_v51_candidate u v S 0 (1/2) hS vs vn z 2 (by norm_num) (by norm_num [hz,Targets.reciprocal])
    have H := (hy_convolution_pointwise_candidate 1 (by norm_num) p₁ q₁ 2 ha hp₁ hq₁ le_rfl (F z) (G z) (mem _ _ fN) (mem _ _ gN)).2
    have J := finite_pair_holder_v51_candidate u (convH 1 (F z) (G z)) (V z) 2 2 halfsum
    have K : ENNReal.ofReal ‖L z‖ ≤ ENNReal.ofReal (Real.sqrt 2) := by
      change ENNReal.ofReal ‖∑ n ∈ u, convH 1 (F z) (G z) n*V z n‖ ≤ _
      exact J.trans (by calc
        _ ≤ (ENNReal.ofReal (Real.sqrt 2)*(seqNorm 1 p₁ (F z)*seqNorm 1 q₁ (G z)))*seqNorm 1 2 (V z) := mul_le_mul_right' H _
        _ ≤ ENNReal.ofReal (Real.sqrt 2)*(1*1)*1 := by gcongr
        _ = _ := by simp)
    exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 K
  have hz : (θ:ℂ) ∈ verticalClosedStrip 0 1 := by simpa [verticalClosedStrip] using hθ
  have H := norm_le_interp_of_mem_verticalClosedStrip₀₁' L hz hdiff.diffContOnCl hBdd hL hR
  have ef : F (θ:ℂ)=f := by funext n; exact affineProfile_center_v51_candidate P 1 A θ cp _
  have eg : G (θ:ℂ)=g := by funext n; exact affineProfile_center_v51_candidate Q 1 B θ cq _
  have ev : V (θ:ℂ)=v := by funext n; exact affineProfile_center_v51_candidate S 0 (1/2) θ cs _
  simpa only [L,ef,eg,ev,Complex.ofReal_re] using H

/-- The endpoint along r=2 used in the interpolation is chosen by the
reciprocal-exponent geometry, not by rounding to an endpoint. -/
theorem low_young_strip_parameters_v51_candidate (p q r : ℝ≥0∞)
    (ha : Targets.YoungAdmissible p q r) (hr₀ : 1 < r) (hr₂ : r < 2) :
    ∃ θ : ℝ, ∃ p₁ q₁ : ℝ≥0∞,
      0 < θ ∧ θ < 1 ∧ θ=2*(1-1/r.toReal) ∧
      Targets.YoungAdmissible p₁ q₁ 2 ∧ p₁ ≤ 2 ∧ q₁ ≤ 2 ∧
      p.toReal*(1*(1-θ)+Targets.reciprocal p₁*θ)=1 ∧
      q.toReal*(1*(1-θ)+Targets.reciprocal q₁*θ)=1 ∧
      (r.toReal/(r.toReal-1))*(0*(1-θ)+(1/2)*θ)=1 := by
  have rt : r ≠ ⊤ := ne_of_lt (hr₂.trans (by norm_num))
  obtain ⟨pt,qt,hp,hq,hr,hpr,hqr,hrel⟩ := young_finite_exponents p q r ha rt
  have P : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono pt ha.1
  have Q : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono qt ha.2.1
  have R : 1 < r.toReal := by simpa using ENNReal.toReal_strict_mono rt hr₀
  have R₂ : r.toReal < 2 := by simpa using ENNReal.toReal_strict_mono (by norm_num : (2:ℝ≥0∞)≠⊤) hr₂
  let θ := 2*(1-1/r.toReal)
  have Hθ : 0 < θ := by dsimp [θ]; have := (div_lt_one hr).2 R; linarith
  have Hθ' : θ < 1 := by
    dsimp [θ]
    have H : 1 / (2 : ℝ) < 1 / r.toReal := one_div_lt_one_div_of_lt hr R₂
    linarith
  let A := 1-(1-1/p.toReal)/θ
  let B := 1-(1-1/q.toReal)/θ
  have AP : 1/r.toReal ≤ 1/p.toReal := one_div_le_one_div_of_le hp hpr
  have BP : 1/r.toReal ≤ 1/q.toReal := one_div_le_one_div_of_le hq hqr
  have AP' : 1/p.toReal ≤ 1 := (div_le_one hp).2 P
  have BP' : 1/q.toReal ≤ 1 := (div_le_one hq).2 Q
  have a0 : 1/2 ≤ A := by
    have H : (1-1/p.toReal)/θ ≤ 1/2 := (div_le_iff₀ Hθ).2 (by dsimp [θ]; linarith)
    dsimp [A]; linarith
  have b0 : 1/2 ≤ B := by
    have H : (1-1/q.toReal)/θ ≤ 1/2 := (div_le_iff₀ Hθ).2 (by dsimp [θ]; linarith)
    dsimp [B]; linarith
  have a1 : A ≤ 1 := by dsimp [A]; exact sub_le_self _ (div_nonneg (by linarith) Hθ.le)
  have b1 : B ≤ 1 := by dsimp [B]; exact sub_le_self _ (div_nonneg (by linarith) Hθ.le)
  have ab : A+B=3/2 := by
    have E : (1 - 1/p.toReal) + (1 - 1/q.toReal) = θ/2 := by
      dsimp [θ]
      linarith [hrel]
    dsimp only [A, B]
    have J : (1 - 1/p.toReal)/θ + (1 - 1/q.toReal)/θ = 1/2 := by
      rw [← add_div, E]
      field_simp [Hθ.ne']
    linarith [J]
  let p₁ : ℝ≥0∞ := (ENNReal.ofReal A)⁻¹
  let q₁ : ℝ≥0∞ := (ENNReal.ofReal B)⁻¹
  have ep : p₁⁻¹ = ENNReal.ofReal A := by simp [p₁]
  have eq : q₁⁻¹ = ENNReal.ofReal B := by simp [q₁]
  have pL : 1 ≤ p₁ := by
    apply ENNReal.inv_le_inv.mp
    rw [ep]; simpa using ENNReal.ofReal_le_ofReal a1
  have qL : 1 ≤ q₁ := by
    apply ENNReal.inv_le_inv.mp
    rw [eq]; simpa using ENNReal.ofReal_le_ofReal b1
  have half : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2 : ℝ) := by
    have E := ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at E
    simpa only [one_div] using E.symm
  have pU : p₁ ≤ 2 := by
    apply ENNReal.inv_le_inv.mp
    rw [ep,half]
    exact ENNReal.ofReal_le_ofReal a0
  have qU : q₁ ≤ 2 := by
    apply ENNReal.inv_le_inv.mp
    rw [eq,half]
    exact ENNReal.ofReal_le_ofReal b0
  have pR : Targets.reciprocal p₁=A := by simp [Targets.reciprocal,ep,show 0≤A by linarith]
  have qR : Targets.reciprocal q₁=B := by simp [Targets.reciprocal,eq,show 0≤B by linarith]
  refine ⟨θ,p₁,q₁,Hθ,Hθ',rfl,⟨pL,qL,by norm_num,?_⟩,pU,qU,?_,?_,?_⟩
  · rw [ep,eq,← ENNReal.ofReal_add (by linarith : 0≤A) (by linarith : 0≤B),ab]
    rw [half, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1/2)]
    congr 1
    norm_num
  · rw [pR]; dsimp [A]; field_simp [Hθ.ne',hp.ne']; ring
  · rw [qR]; dsimp [B]; field_simp [Hθ.ne',hq.ne']; ring
  · dsimp [θ]; field_simp [hr.ne',show r.toReal-1≠0 by linarith]; ring

/-- Convert the normalized pairing estimate into an actual normalized
output norm by testing against its explicit complex norming vector. -/
theorem hartley_normalized_low_v51_candidate {d : ℕ} (hd : 0 < d)
    (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r) (hr₀ : 1 < r) (hr₂ : r < 2)
    (s t : Finset (Lattice d)) (f g : Seq d)
    (fs : ∀ n ∉ s, f n=0) (gs : ∀ n ∉ t, g n=0)
    (fn : ∑ n ∈ s, ‖f n‖^p.toReal=1) (gn : ∑ n ∈ t, ‖g n‖^q.toReal=1) :
    seqNorm 1 r (convH 1 f g) ≤ ENNReal.ofReal (2^(Targets.reciprocal r)) := by
  classical
  have rt : r ≠ ⊤ := ne_of_lt (hr₂.trans (by norm_num))
  obtain ⟨pt,qt,hp,hq,hr,hpr,hqr,hrel⟩ := young_finite_exponents p q r ha rt
  have R : 1 < r.toReal := by simpa using ENNReal.toReal_strict_mono rt hr₀
  obtain ⟨θ,p₁,q₁,hθ,hθ',hθE,hA,hp₁,hq₁,cp,cq,cs⟩ := low_young_strip_parameters_v51_candidate p q r ha hr₀ hr₂
  let u := hartleyOutput s t
  let Z := convH 1 f g
  have zs : ∀ n ∉ u, Z n=0 := by
    intro n hn
    simpa [Z,convH_supported_pair 1 s t f g fs gs] using signedPair_supported s t f g hartleyCoeff n hn
  let M := ∑ n ∈ u, ‖Z n‖^r.toReal
  let W := M^(1/r.toReal)
  have m0 : 0 ≤ M := Finset.sum_nonneg (fun n _ => Real.rpow_nonneg (norm_nonneg _) _)
  rw [seqNorm_finite_real u Z r (ne_of_gt (zero_lt_one.trans_le ha.2.2.1)) rt zs]
  change ENNReal.ofReal W ≤ _
  by_cases hm : M=0
  · have E : W = 0 := by
      unfold W
      rw [hm, Real.zero_rpow (ne_of_gt (one_div_pos.mpr hr))]
    rw [E, ENNReal.ofReal_zero]
    exact bot_le
  have Wp : 0 < W := Real.rpow_pos_of_pos (lt_of_le_of_ne m0 (Ne.symm hm)) _
  have Wpow : W^r.toReal=M := by
    unfold W
    rw [← Real.rpow_mul m0,one_div,inv_mul_cancel₀ hr.ne',Real.rpow_one]
  let S := r.toReal/(r.toReal-1)
  have Spos : 0 < S := div_pos hr (by linarith)
  have SR : (r.toReal-1)*S=r.toReal := by dsimp [S]; field_simp [show r.toReal-1≠0 by linarith]
  let v : Seq d := fun n => normingVector r.toReal W (Z n)
  have vs : ∀ n ∉ u, v n=0 := by intro n hn; simp [v,normingVector,zs n hn]
  have vn : ∑ n ∈ u, ‖v n‖^S=1 := by
    have E (n : Lattice d) : ‖v n‖^S = ‖Z n‖^r.toReal / W^r.toReal := by
      change ‖normingVector r.toReal W (Z n)‖^S = _
      rw [normingVector_norm_candidate r.toReal W R Wp,
        ← Real.rpow_mul (div_nonneg (norm_nonneg _) Wp.le), SR,
        Real.div_rpow (norm_nonneg _) Wp.le]
    simp only [E]
    rw [← Finset.sum_div]
    change M/(W^r.toReal)=1
    rw [Wpow,div_self hm]
  have H := hartley_normalized_strip_v51_candidate hd s t u f g v p.toReal q.toReal S θ p₁ q₁ hp hq Spos
    ⟨hθ.le,hθ'.le⟩ hA hp₁ hq₁ cp cq cs fs gs vs fn gn vn
  have pair : (∑ n ∈ u, Z n*v n) = (W:ℂ) := by
    simp only [v,normingVector_pair_candidate r.toReal W R Wp,← Complex.ofReal_sum]
    rw [← Finset.sum_div]
    change ((M/W^(r.toReal-1):ℝ):ℂ)=(W:ℂ)
    congr 1
    rw [← Wpow]
    have E : W^r.toReal=W^(r.toReal-1)*W := by
      calc
        W^r.toReal = W^(r.toReal - 1 + 1) := by congr 1; ring
        _ = W^(r.toReal - 1)*W^ (1:ℝ) := Real.rpow_add Wp _ _
        _ = W^(r.toReal - 1)*W := by rw [Real.rpow_one]
    rw [E]; field_simp [(Real.rpow_pos_of_pos Wp _).ne']
  change ‖∑ n ∈ u, Z n*v n‖ ≤ _ at H
  rw [pair,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Wp] at H
  have E : (2:ℝ)^(1-θ)*(Real.sqrt 2)^θ = 2^(Targets.reciprocal r) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by norm_num : (0:ℝ)≤2),← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    rw [hθE]; simp only [Targets.reciprocal,ENNReal.toReal_inv,one_div]; ring
  rw [E] at H
  exact ENNReal.ofReal_le_ofReal H

/-- Scalar homogeneity at finite supports, directly from the actual pair expansion. -/
theorem convH_finite_scale_v51_candidate {d : ℕ} (s t : Finset (Lattice d)) (f g : Seq d)
    (fs : ∀ n ∉ s, f n=0) (gs : ∀ n ∉ t, g n=0) (a b : ℂ) :
    convH 1 (fun n => a*f n) (fun n => b*g n) = fun n => (a*b)*convH 1 f g n := by
  funext n
  rw [convH_supported_pair 1 s t _ _ (by intro x hx; simp [fs x hx]) (by intro x hx; simp [gs x hx]),
    convH_supported_pair 1 s t f g fs gs]
  simp only [Complex.ofReal_one,one_pow,one_mul,signedPair,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x hx
  apply Finset.sum_congr rfl; intro y hy
  ring_nf

/-- Full finite-input ratio bound for 1<r<2. -/
theorem hartley_finite_low_v51_candidate {d : ℕ} (hd : 0 < d)
    (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r) (hr₀ : 1 < r) (hr₂ : r < 2)
    (f g : FinSeq d) (hf : f≠0) (hg : g≠0) :
    seqNorm 1 r (convH 1 f g) ≤ ENNReal.ofReal (2^(Targets.reciprocal r))*(seqNorm 1 p f*seqNorm 1 q g) := by
  have rt : r ≠ ⊤ := ne_of_lt (hr₂.trans (by norm_num))
  obtain ⟨pt,qt,hp,hq,hr,hpr,hqr,hrel⟩ := young_finite_exponents p q r ha rt
  let s := f.support
  let t := g.support
  have fs : ∀ n ∉ s, f n=0 := fun n hn => Finsupp.notMem_support_iff.mp hn
  have gs : ∀ n ∉ t, g n=0 := fun n hn => Finsupp.notMem_support_iff.mp hn
  let A := ∑ n ∈ s, ‖f n‖^p.toReal
  let B := ∑ n ∈ t, ‖g n‖^q.toReal
  let X := A^(1/p.toReal)
  let Y := B^(1/q.toReal)
  have Ap : 0 < A := finsupp_moment_pos f hf _
  have Bp : 0 < B := finsupp_moment_pos g hg _
  have Xp : 0 < X := Real.rpow_pos_of_pos Ap _
  have Yp : 0 < Y := Real.rpow_pos_of_pos Bp _
  have Xpow : X^p.toReal=A := by unfold X; rw [← Real.rpow_mul Ap.le,one_div,inv_mul_cancel₀ hp.ne',Real.rpow_one]
  have Ypow : Y^q.toReal=B := by unfold Y; rw [← Real.rpow_mul Bp.le,one_div,inv_mul_cancel₀ hq.ne',Real.rpow_one]
  let F : Seq d := fun n => (X:ℂ)⁻¹*f n
  let G : Seq d := fun n => (Y:ℂ)⁻¹*g n
  have fS : ∀ n ∉ s, F n=0 := by intro n hn; simp [F,fs n hn]
  have gS : ∀ n ∉ t, G n=0 := by intro n hn; simp [G,gs n hn]
  have fn : ∑ n ∈ s, ‖F n‖^p.toReal=1 := by
    have E (n : Lattice d) : ‖F n‖^p.toReal = ‖f n‖^p.toReal / X^p.toReal := by
      change ‖(X:ℂ)⁻¹ * f n‖^p.toReal = _
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Xp,
        ← div_eq_inv_mul, Real.div_rpow (norm_nonneg _) Xp.le]
    simp only [E]
    rw [← Finset.sum_div]
    change A/X^p.toReal=1; rw [Xpow,div_self Ap.ne']
  have gn : ∑ n ∈ t, ‖G n‖^q.toReal=1 := by
    have E (n : Lattice d) : ‖G n‖^q.toReal = ‖g n‖^q.toReal / Y^q.toReal := by
      change ‖(Y:ℂ)⁻¹ * g n‖^q.toReal = _
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Yp,
        ← div_eq_inv_mul, Real.div_rpow (norm_nonneg _) Yp.le]
    simp only [E]
    rw [← Finset.sum_div]
    change B/Y^q.toReal=1; rw [Ypow,div_self Bp.ne']
  have H := hartley_normalized_low_v51_candidate hd p q r ha hr₀ hr₂ s t F G fS gS fn gn
  have eF : (fun n => (X:ℂ)*F n) = (f:Seq d) := by
    funext n; simp [F,show (X:ℂ)≠0 by exact_mod_cast Xp.ne']
  have eG : (fun n => (Y:ℂ)*G n) = (g:Seq d) := by
    funext n; simp [G,show (Y:ℂ)≠0 by exact_mod_cast Yp.ne']
  have E := convH_finite_scale_v51_candidate s t F G fS gS (X:ℂ) (Y:ℂ)
  rw [eF,eG] at E
  rw [E,seqNorm_scalar,seqNorm_finite_real s f p (ne_of_gt (zero_lt_one.trans_le ha.1)) pt fs,
    seqNorm_finite_real t g q (ne_of_gt (zero_lt_one.trans_le ha.2.1)) qt gs]
  have J : ‖(X:ℂ)*(Y:ℂ)‖ₑ = ENNReal.ofReal X*ENNReal.ofReal Y := by
    rw [← ofReal_norm_eq_enorm,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos Xp,abs_of_pos Yp,ENNReal.ofReal_mul Xp.le]
  rw [J]
  change (ENNReal.ofReal X*ENNReal.ofReal Y)*seqNorm 1 r (convH 1 F G) ≤ _*(ENNReal.ofReal X*ENNReal.ofReal Y)
  rw [mul_comm (ENNReal.ofReal (2^(Targets.reciprocal r)))]
  exact mul_le_mul_left' H _

/-- Original complete weighted interpolation target, including r=1 and r≥2.
No one-dimensional interpolation hypothesis is used. -/
theorem interpolatedYoung_v51_candidate : Targets.InterpolatedYoung := by
  intro d h p q r hd hh ha hp hq
  by_cases hr : 2 ≤ r
  · exact interpolated_young_large_r_candidate d h hh hd p q r ha hp hq hr
  have hr₂ : r < 2 := lt_of_not_ge hr
  rw [if_pos hr₂.le]
  by_cases he : r=1
  · subst r
    obtain ⟨pt,qt,_,_,_,hpr,hqr,_⟩ := young_finite_exponents p q 1 ha (by norm_num)
    have P : p.toReal=1 := le_antisymm (by simpa using hpr) (by simpa using ENNReal.toReal_mono pt ha.1)
    have Q : q.toReal=1 := le_antisymm (by simpa using hqr) (by simpa using ENNReal.toReal_mono qt ha.2.1)
    have pp : p=1 := by rw [← ENNReal.ofReal_toReal pt,P,ENNReal.ofReal_one]
    have qq : q=1 := by rw [← ENNReal.ofReal_toReal qt,Q,ENNReal.ofReal_one]
    subst p; subst q
    simpa [Targets.reciprocal] using (KFull_H_HF_le_two h hh 1 1 1 young_one_one_one (d:=d)).1
  have hr₀ : 1 < r := lt_of_le_of_ne ha.2.2.1 (Ne.symm he)
  rw [signed_KFull_eq_K _ hartleyCoeff h hh p q r ha (convH_eq_signed h),
    K_weight_invariant _ h hh p q r ha (convH_scale h)]
  unfold Targets.K
  apply iSup_le; intro f
  apply iSup_le; intro g
  have f0 : (f.val:Seq d)≠0 := by intro E; apply f.property; ext n; exact congrFun E n
  have g0 : (g.val:Seq d)≠0 := by intro E; apply g.property; ext n; exact congrFun E n
  have pp : p≠0 := ne_of_gt (zero_lt_one.trans_le ha.1)
  have qq : q≠0 := ne_of_gt (zero_lt_one.trans_le ha.2.1)
  have hden := mul_ne_zero (seqNorm_ne_zero_of_ne_zero 1 (by norm_num) p pp _ f0) (seqNorm_ne_zero_of_ne_zero 1 (by norm_num) q qq _ g0)
  have ht := (ENNReal.mul_lt_top (finsupp_seqMem 1 (by norm_num) p pp f.val).2 (finsupp_seqMem 1 (by norm_num) q qq g.val).2).ne
  exact (ENNReal.div_le_iff hden ht).2 (hartley_finite_low_v51_candidate hd p q r ha hr₀ hr₂ f.val g.val f.property g.property)

set_option maxHeartbeats 2000000 in
/-- The printed three-way minimum, not just the improved constant in Targets. -/
theorem interpolatedYoung_pointwise_v51_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (hd : 0 < d) (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r)
    (hp : p ≤ 2) (hq : q ≤ 2) (f g : Seq d) (hf : SeqMem h p f) (hg : SeqMem h q g) :
    seqNorm h r (convH h f g) ≤
      min (min 2 (ENNReal.ofReal (Real.rpow 2 (Targets.theta p q r))))
        (ENNReal.ofReal (if r ≤ 2 then Real.rpow 2 (Targets.reciprocal r) else Real.sqrt 2)) *
      (seqNorm h p f * seqNorm h q g) := by
  let C := ENNReal.ofReal (if r ≤ 2 then Real.rpow 2 (Targets.reciprocal r) else Real.sqrt 2)
  have A := (conv_young_pointwise_candidate h hh p q r ha f g hf hg).1
  have B : seqNorm h r (convH h f g) ≤ C*(seqNorm h p f * seqNorm h q g) := by
    by_cases f0 : f=0
    · subst f; simpa [seqNorm] using A
    by_cases g0 : g=0
    · subst g; simpa [seqNorm] using A
    have J : Targets.KFull (@convH d) h p q r ≤ C :=
      interpolatedYoung_v51_candidate d h p q r hd hh ha hp hq
    let f' : {f : Seq d // f ≠ 0 ∧ SeqMem h p f} := ⟨f,f0,hf⟩
    let g' : {g : Seq d // g ≠ 0 ∧ SeqMem h q g} := ⟨g,g0,hg⟩
    have T : seqNorm h r (convH h f g)/(seqNorm h p f*seqNorm h q g) ≤ Targets.KFull (@convH d) h p q r := by
      unfold Targets.KFull
      change seqNorm h r (convH h f'.val g'.val) /
        (seqNorm h p f'.val * seqNorm h q g'.val) ≤ _
      exact le_iSup_of_le f' (le_iSup_of_le g' le_rfl)
    exact (ENNReal.div_le_iff
      (mul_ne_zero (seqNorm_ne_zero_of_ne_zero h hh p (ne_of_gt (zero_lt_one.trans_le ha.1)) f f0)
        (seqNorm_ne_zero_of_ne_zero h hh q (ne_of_gt (zero_lt_one.trans_le ha.2.1)) g g0))
      (ENNReal.mul_lt_top hf.2 hg.2).ne).1 (T.trans J)
  change seqNorm h r (convH h f g) ≤
    min (min 2 (ENNReal.ofReal (Real.rpow 2 (Targets.theta p q r)))) C *
      (seqNorm h p f * seqNorm h q g)
  rcases le_total (min 2 (ENNReal.ofReal (Real.rpow 2 (Targets.theta p q r)))) C with H|H
  · rw [min_eq_left H]
    exact A
  · rw [min_eq_right H]
    exact B

end Hartley
