import Hartley.YoungSharp

open scoped BigOperators ENNReal
open MeasureTheory
namespace Hartley

/-- Reflection preserves the actual weighted norm. -/
theorem seqNorm_reflect {d : ℕ} (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞)
    (hp : p ≠ 0) (f : Seq d) : seqNorm h p (reflect f) = seqNorm h p f := by
  rw [seqNorm_weight h hh p, seqNorm_weight h hh p, seqNorm_one_count, seqNorm_one_count]
  congr 1
  exact count_norm_equiv f (Equiv.neg _) p hp

theorem seqMem_reflect {d : ℕ} (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞)
    (hp : p ≠ 0) (f : Seq d) (hf : SeqMem h p f) : SeqMem h p (reflect f) := by
  refine ⟨(measurable_of_countable (reflect f)).aestronglyMeasurable, ?_⟩
  change seqNorm h p (reflect f) < ⊤
  rw [seqNorm_reflect h hh p hp f]
  exact hf.2

/-- The four original signed terms are ordinary Fourier convolutions with
reflected inputs. This equality is on the full Young domain. -/
theorem hartley_fourier_expansion {d : ℕ} (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞)
    (ha : Targets.YoungAdmissible p q r) (f g : Seq d) (hf : SeqMem h p f) (hg : SeqMem h q g) :
    convH h f g = fun z => (convF h f g z + convF h f (reflect g) z +
      convF h (reflect f) g z - convF h (reflect f) (reflect g) z)/2 := by
  funext z
  have h1 := (young_absolute_signed h hh p q r ha f g hf hg z (0 : Fin 4)).of_norm
  have h2 := (young_absolute_signed h hh p q r ha f g hf hg z (1 : Fin 4)).of_norm
  have h3 := (young_absolute_signed h hh p q r ha f g hf hg z (2 : Fin 4)).of_norm
  have h4 := (young_absolute_signed h hh p q r ha f g hf hg z (3 : Fin 4)).of_norm
  change Summable (fun m => f m * g (z-m)) at h1
  change Summable (fun m => f m * g (m-z)) at h2
  change Summable (fun m => f m * g (z+m)) at h3
  change Summable (fun m => f m * g (-z-m)) at h4
  have E3 : (∑' m, f m * g (z+m)) = ∑' m, f (-m) * g (z-m) := by
    calc
      _ = ∑' m, f (-m) * g (z+(-m)) :=
        ((Equiv.neg (Lattice d)).tsum_eq (fun m => f m * g (z+m))).symm
      _ = _ := by simp only [sub_eq_add_neg]
  have E4 : (∑' m, f m * g (-z-m)) = ∑' m, f (-m) * g (-(z-m)) := by
    calc
      _ = ∑' m, f (-m) * g (-z-(-m)) :=
        ((Equiv.neg (Lattice d)).tsum_eq (fun m => f m * g (-z-m))).symm
      _ = _ := by
        apply tsum_congr
        intro m
        rw [show -z-(-m) = -(z-m) by abel]
  have E2 : (∑' m, f m * g (m-z)) = ∑' m, f m * g (-(z-m)) := by
    apply tsum_congr
    intro m
    rw [show m-z = -(z-m) by abel]
  unfold convH convF reflect
  have E : (fun m : Lattice d => f m * (g (z-m) + g (m-z) + g (z+m) - g (-z-m))) =
      (fun m => f m*g (z-m) + f m*g (m-z) + f m*g (z+m) - f m*g (-z-m)) := by
    funext m; ring
  rw [E, ((h1.add h2).add h3).tsum_sub h4, (h1.add h2).tsum_add h3, h1.tsum_add h2, E2, E3, E4]
  ring

theorem mixed_fourier_expansion {d : ℕ} (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞)
    (ha : Targets.YoungAdmissible p q r) (f g : Seq d) (hf : SeqMem h p f) (hg : SeqMem h q g) :
    convHF h f g = fun z => (convF h f g z + convF h (reflect f) g z +
      Complex.I * convF h (reflect f) (reflect g) z - Complex.I * convF h f (reflect g) z)/2 := by
  funext z
  have h1 := (young_absolute_signed h hh p q r ha f g hf hg z (0 : Fin 4)).of_norm
  have h2 := (young_absolute_signed h hh p q r ha f g hf hg z (1 : Fin 4)).of_norm
  have h3 := (young_absolute_signed h hh p q r ha f g hf hg z (2 : Fin 4)).of_norm
  have h4 := (young_absolute_signed h hh p q r ha f g hf hg z (3 : Fin 4)).of_norm
  change Summable (fun m => f m * g (z-m)) at h1
  change Summable (fun m => f m * g (m-z)) at h2
  change Summable (fun m => f m * g (z+m)) at h3
  change Summable (fun m => f m * g (-z-m)) at h4
  have E3 : (∑' m, f m * g (z+m)) = ∑' m, f (-m) * g (z-m) := by
    calc
      _ = ∑' m, f (-m) * g (z+(-m)) :=
        ((Equiv.neg (Lattice d)).tsum_eq (fun m => f m * g (z+m))).symm
      _ = _ := by simp only [sub_eq_add_neg]
  have E4 : (∑' m, f m * g (-z-m)) = ∑' m, f (-m) * g (-(z-m)) := by
    calc
      _ = ∑' m, f (-m) * g (-z-(-m)) :=
        ((Equiv.neg (Lattice d)).tsum_eq (fun m => f m * g (-z-m))).symm
      _ = _ := by
        apply tsum_congr
        intro m
        rw [show -z-(-m) = -(z-m) by abel]
  have E2 : (∑' m, f m * g (m-z)) = ∑' m, f m * g (-(z-m)) := by
    apply tsum_congr
    intro m
    rw [show m-z = -(z-m) by abel]
  unfold convHF convF reflect
  have E : (fun m : Lattice d => f m * (g (z-m) + g (z+m) + Complex.I*g (-z-m) - Complex.I*g (m-z))) =
      (fun m => f m*g (z-m) + f m*g (z+m) + Complex.I*(f m*g (-z-m)) - Complex.I*(f m*g (m-z))) := by
    funext m; ring
  rw [E, ((h1.add h3).add (h4.mul_left Complex.I)).tsum_sub (h2.mul_left Complex.I),
    (h1.add h3).tsum_add (h4.mul_left Complex.I), h1.tsum_add h3, tsum_mul_left, tsum_mul_left, E2,E3,E4]
  ring

/-- Triangle inequality on the original weighted sequence norm. -/
theorem seqNorm_add_bound {d : ℕ} (h : ℝ) (p : ℝ≥0∞) (hp : 1 ≤ p) (f g : Seq d) :
    seqNorm h p (f+g) ≤ seqNorm h p f + seqNorm h p g := by
  exact eLpNorm_add_le (measurable_of_countable f).aestronglyMeasurable
    (measurable_of_countable g).aestronglyMeasurable hp

/-- Four signed terms, each with half the magnitude, give constant 2. -/
theorem four_half_norm_bound {d : ℕ} (h : ℝ) (r : ℝ≥0∞) (hr : 1 ≤ r)
    (A B C D : Seq d) (M : ℝ≥0∞)
    (hA : seqNorm h r A ≤ M) (hB : seqNorm h r B ≤ M)
    (hC : seqNorm h r C ≤ M) (hD : seqNorm h r D ≤ M) :
    seqNorm h r (fun z => (A z + B z + C z - D z)/2) ≤ 2*M := by
  have E : (fun z => (A z + B z + C z - D z)/2) =
      (fun z => (1/2 : ℂ) * (A+B+C+(-D)) z) := by
    funext z; simp only [Pi.add_apply, Pi.neg_apply]; ring
  have hneg : seqNorm h r (-D) = seqNorm h r D := by simp [seqNorm]
  rw [E, seqNorm_scalar]
  have hn : ‖(1/2 : ℂ)‖ₑ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ofReal_norm_eq_enorm]
    norm_num [norm_div]
    calc
      ENNReal.ofReal (1 / 2) = ENNReal.ofReal 1 / ENNReal.ofReal 2 :=
        ENNReal.ofReal_div_of_pos (by norm_num)
      _ = _ := by simp [div_eq_mul_inv]
  rw [hn]
  calc
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (seqNorm h r (A+B+C) + seqNorm h r (-D)) :=
      mul_le_mul_left' (seqNorm_add_bound h r hr _ _) _
    _ ≤ (2 : ℝ≥0∞)⁻¹ * ((M+M+M)+M) := by
      apply mul_le_mul_left'
      apply add_le_add
      · exact (seqNorm_add_bound h r hr _ _).trans (add_le_add ((seqNorm_add_bound h r hr A B).trans (add_le_add hA hB)) hC)
      · rw [hneg]; exact hD
    _ = 2*M := by
      have E : M+M+M+M = 4*M := by
        rw [show (4 : ℝ≥0∞) = 1+1+1+1 by norm_num]
        simp only [add_mul, one_mul]
      rw [E, ← mul_assoc]
      have hcoef : (2 : ℝ≥0∞)⁻¹ * 4 = 2 := by
        calc
          (2 : ℝ≥0∞)⁻¹ * 4 = (2 : ℝ≥0∞)⁻¹ * (2 * 2) := by norm_num
          _ = 2 := ENNReal.inv_mul_cancel_left
            (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ⊤)
      rw [hcoef]

/-- Uniform upper bounds on both actual direct Hartley products, not on
an auxiliary finite model. -/
theorem hartley_young_two {d : ℕ} (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞)
    (ha : Targets.YoungAdmissible p q r) (f g : Seq d) (hf : SeqMem h p f) (hg : SeqMem h q g) :
    seqNorm h r (convH h f g) ≤ 2*(seqNorm h p f * seqNorm h q g) ∧
    seqNorm h r (convHF h f g) ≤ 2*(seqNorm h p f * seqNorm h q g) := by
  have hp : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.1)
  have hq : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.2.1)
  have hfR := seqMem_reflect h hh p hp f hf
  have hgR := seqMem_reflect h hh q hq g hg
  let M := seqNorm h p f * seqNorm h q g
  have A : seqNorm h r (convF h f g) ≤ M := fourier_young_bound h hh p q r ha f g hf hg
  have B : seqNorm h r (convF h f (reflect g)) ≤ M := by
    simpa only [seqNorm_reflect h hh q hq g, M] using fourier_young_bound h hh p q r ha f (reflect g) hf hgR
  have C : seqNorm h r (convF h (reflect f) g) ≤ M := by
    simpa only [seqNorm_reflect h hh p hp f, M] using fourier_young_bound h hh p q r ha (reflect f) g hfR hg
  have D : seqNorm h r (convF h (reflect f) (reflect g)) ≤ M := by
    simpa only [seqNorm_reflect h hh p hp f, seqNorm_reflect h hh q hq g, M] using
      fourier_young_bound h hh p q r ha (reflect f) (reflect g) hfR hgR
  have iNorm (u : Seq d) : seqNorm h r (fun z => Complex.I * u z) = seqNorm h r u := by
    rw [seqNorm_scalar]
    simp [← ofReal_norm_eq_enorm]
  constructor
  · rw [hartley_fourier_expansion h hh p q r ha f g hf hg]
    exact four_half_norm_bound h r ha.2.2.1 _ _ _ _ M A B C D
  · rw [mixed_fourier_expansion h hh p q r ha f g hf hg]
    exact four_half_norm_bound h r ha.2.2.1 _ _ _ _ M A C (by rw [iNorm]; exact D) (by rw [iNorm]; exact B)

/-- A uniform full-domain norm inequality bounds the sharp ratio. -/
theorem KFull_le_of_bound {d : ℕ} (B : Targets.Product d) (h : ℝ) (hh : 0 < h)
    (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r) (C : ℝ≥0∞)
    (H : ∀ f g : Seq d, SeqMem h p f → SeqMem h q g →
      seqNorm h r (B h f g) ≤ C*(seqNorm h p f*seqNorm h q g)) : Targets.KFull B h p q r ≤ C := by
  unfold Targets.KFull
  apply iSup_le; intro f
  apply iSup_le; intro g
  have hp : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.1)
  have hq : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.2.1)
  have h0 := mul_ne_zero (seqNorm_ne_zero_of_ne_zero h hh p hp f.val f.property.1)
    (seqNorm_ne_zero_of_ne_zero h hh q hq g.val g.property.1)
  have ht := (ENNReal.mul_lt_top f.property.2.2 g.property.2.2).ne
  exact (ENNReal.div_le_iff h0 ht).2 (H f.val g.val f.property.2 g.property.2)

theorem KFull_H_HF_le_two {d : ℕ} (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞)
    (ha : Targets.YoungAdmissible p q r) :
    Targets.KFull (@convH d) h p q r ≤ 2 ∧ Targets.KFull (@convHF d) h p q r ≤ 2 := by
  constructor
  · exact KFull_le_of_bound _ h hh p q r ha 2 (fun f g hf hg => (hartley_young_two h hh p q r ha f g hf hg).1)
  · exact KFull_le_of_bound _ h hh p q r ha 2 (fun f g hf hg => (hartley_young_two h hh p q r ha f g hf hg).2)

end Hartley
