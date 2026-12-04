import Hartley.HartleyYoungBound

open scoped BigOperators ENNReal
open MeasureTheory
namespace Hartley

/-! Absolute double-series factorization and the concrete Fourier convolution.
All reindexings are bijections, not formal rearrangements of conditional sums. -/

theorem product_norm_summable {X Y : Type*} (f : X → ℂ) (g : Y → ℂ)
    (hf : Summable (fun x => ‖f x‖)) (hg : Summable (fun y => ‖g y‖)) :
    Summable (fun xy : X × Y => ‖f xy.1 * g xy.2‖) := by
  simp only [norm_mul]
  apply (summable_prod_of_nonneg (f := fun xy : X × Y => ‖f xy.1‖ * ‖g xy.2‖)
    (fun xy => mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
  refine ⟨fun x => hg.mul_left ‖f x‖, ?_⟩
  simp_rw [tsum_mul_left]
  exact hf.mul_right _

/-- Coordinates `(output, first input)` are equivalent to the two input indices. -/
def sumCoordinates (X : Type*) [AddCommGroup X] : X × X ≃ X × X where
  toFun z := (z.2, z.1-z.2)
  invFun xy := (xy.1+xy.2, xy.1)
  left_inv := by
    intro z
    apply Prod.ext
    · change z.2 + (z.1 - z.2) = z.1
      abel
    · rfl
  right_inv := by
    intro z
    apply Prod.ext
    · rfl
    · change z.1 + z.2 - z.1 = z.2
      abel

/-- General convolution identity for any multiplicative unit-modulus character.
This applies to every h-Fourier kernel, and does not require Plancherel. -/
theorem character_convolution_sum {X : Type*} [AddCommGroup X]
    (f g χ : X → ℂ) (hf : Summable (fun x => ‖f x‖))
    (hg : Summable (fun x => ‖g x‖)) (hχ : ∀ x, ‖χ x‖ = 1)
    (hmul : ∀ x y, χ (x+y) = χ x * χ y) :
    (∑' z, (∑' m, f m * g (z-m)) * χ z) =
      (∑' x, f x * χ x) * (∑' y, g y * χ y) := by
  let A : X × X → ℂ := fun xy => (f xy.1 * χ xy.1) * (g xy.2 * χ xy.2)
  have hfχ : Summable (fun x => ‖f x * χ x‖) := by
    simpa only [norm_mul, hχ, mul_one] using hf
  have hgχ : Summable (fun y => ‖g y * χ y‖) := by
    simpa only [norm_mul, hχ, mul_one] using hg
  have ha : Summable A := (product_norm_summable _ _ hfχ hgχ).of_norm
  have hb : Summable (A ∘ sumCoordinates X) := (sumCoordinates X).summable_iff.mpr ha
  have hrow (z m : X) : A (sumCoordinates X (z,m)) = (f m * g (z-m)) * χ z := by
    change (f m * χ m) * (g (z-m) * χ (z-m)) = _
    have E : m + (z-m) = z := by abel
    have H : χ z = χ m * χ (z-m) := by rw [← hmul, E]
    rw [H]
    ring
  calc
    _ = ∑' z, ∑' m, (A ∘ sumCoordinates X) (z,m) := by
      apply tsum_congr
      intro z
      simp only [Function.comp_apply, hrow, tsum_mul_right]
    _ = ∑' zm : X × X, (A ∘ sumCoordinates X) zm := hb.tsum_prod.symm
    _ = ∑' xy : X × X, A xy := (sumCoordinates X).tsum_eq A
    _ = ∑' x, ∑' y, A (x,y) := ha.tsum_prod
    _ = _ := by simp only [A, tsum_mul_left, tsum_mul_right]

/-- Infinite-series Fourier factorization, on the actual weighted l1 domain. -/
theorem fourier_convolution_factorization {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f g : Seq d) (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) (y : Frequency d) :
    fourier h (convF h f g) y = fourier h f y * fourier h g y := by
  have H := character_convolution_sum f g (fun n => fourierKernel (phase h n y))
    (seqMem_one_summable h hh f hf) (seqMem_one_summable h hh g hg)
    (fun n => fourierKernel_norm _) (fun x z => by
      change fourierKernel (phase h (x + z) y) =
        fourierKernel (phase h x y) * fourierKernel (phase h z y)
      rw [phase_add_lattice, fourierKernel_add])
  unfold fourier convF
  have E : (fun n : Lattice d => ((h : ℂ)^d * (∑' m, f m * g (n-m))) * fourierKernel (phase h n y)) =
      (fun n => (h : ℂ)^d * ((∑' m, f m * g (n-m)) * fourierKernel (phase h n y))) := by
    funext n; ring
  rw [E, tsum_mul_left, H]
  ring

theorem fourierFactorization_candidate : Targets.FourierFactorization := by
  intro d h f g hh hf hg y
  exact fourier_convolution_factorization h hh f g hf hg y

/-- Commutativity is an exact affine reindexing. No interchange of sums is needed. -/
theorem convF_comm_series {d : ℕ} (h : ℝ) (f g : Seq d) :
    convF h f g = convF h g f := by
  funext z
  unfold convF
  congr 1
  have hinv (m : Lattice d) : z - (z - m) = m := by
    funext j
    change z j - (z j - m j) = m j
    omega
  let e : Lattice d ≃ Lattice d := {
    toFun := fun m => z-m
    invFun := fun m => z-m
    left_inv := hinv
    right_inv := hinv }
  calc
    (∑' m, f m * g (z-m)) = ∑' m, f (e m) * g (z-e m) :=
      (e.tsum_eq (fun m => f m * g (z-m))).symm
    _ = _ := by
      apply tsum_congr
      intro m
      change f (z-m) * g (z-(z-m)) = _
      rw [hinv m, mul_comm]

/-- The paper's normalized delta is an identity for the original series. -/
theorem convF_delta_left {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) :
    convF h (delta h 0) f = f := by
  classical
  funext z
  unfold convF
  rw [tsum_eq_single (0 : Lattice d)]
  · have hdelta : delta h (0 : Lattice d) 0 = ((h : ℂ)^d)⁻¹ := by
      simp [delta]
    rw [hdelta, sub_zero]
    have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc), one_mul]
  · intro m hm
    simp [delta, hm]

theorem convF_delta_right {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) :
    convF h f (delta h 0) = f := by
  rw [convF_comm_series, convF_delta_left h hh]

/-- Closure of the weighted l1 domain by the previously developed Young bound. -/
theorem convF_mem_one {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) : SeqMem h 1 (convF h f g) := by
  have ha : Targets.YoungAdmissible 1 1 1 := by norm_num [Targets.YoungAdmissible]
  exact ⟨(measurable_of_countable (convF h f g)).aestronglyMeasurable,
    (fourier_young_bound h hh 1 1 1 ha f g hf hg).trans_lt (ENNReal.mul_lt_top hf.2 hg.2)⟩

/-- Invert the joint conversion formula on the actual l1 domain. -/
theorem fourier_from_joint {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) (y : Frequency d) :
    fourier h f y = b * jointHartley h f y + a * jointHartley h f (-y) := by
  have hs := seqMem_one_summable h hh f hf
  rw [joint_series_conversion h f hs y, joint_series_conversion h f hs (-y), neg_neg]
  symm
  calc
    _ = (2*a*b) * fourier h f y + (a*a+b*b) * fourier h f (-y) := by ring
    _ = _ := by rw [coeff_twice_prod, coeff_sq_sum]; ring

/-- Bracewell product formula on the full weighted l1 × l1 domain. -/
theorem bracewellFormula_candidate : Targets.BracewellFormula := by
  intro d h f g hh hf hg y
  have hk := convF_mem_one h hh f g hf hg
  rw [joint_series_conversion h (convF h f g) (seqMem_one_summable h hh _ hk) y,
    fourier_convolution_factorization h hh f g hf hg y,
    fourier_convolution_factorization h hh f g hf hg (-y)]
  rw [fourier_from_joint h hh f hf y, fourier_from_joint h hh g hg y,
    fourier_from_joint h hh f hf (-y), fourier_from_joint h hh g hg (-y), neg_neg]
  simpa only [mul_assoc, add_comm] using bracewell_conversion (jointHartley h f y) (jointHartley h f (-y))
    (jointHartley h g y) (jointHartley h g (-y))

/-- Even-kernel transform identity, in addition to direct convolution cancellation. -/
theorem even_kernel_transform {d : ℕ} (h : ℝ) (hh : 0 < h) (k f : Seq d)
    (hk : SeqMem h 1 k) (hf : SeqMem h 1 f) (he : reflect k = k) (y : Frequency d) :
    jointHartley h (convF h k f) y = fourier h k y * jointHartley h f y := by
  have H : fourier h k (-y) = fourier h k y := by rw [← fourier_reflect, he]
  rw [joint_series_conversion h _ (seqMem_one_summable h hh _ (convF_mem_one h hh k f hk hf)) y,
    fourier_convolution_factorization h hh k f hk hf y,
    fourier_convolution_factorization h hh k f hk hf (-y), H,
    joint_series_conversion h f (seqMem_one_summable h hh f hf) y]
  ring

theorem evenKernel_candidate : Targets.EvenKernel := by
  intro d h p k f hh hp hk hf he
  exact even_kernel_weighted h hh p (ne_of_gt (zero_lt_one.trans_le hp)) k f hk hf he

/-- All clauses of the Fourier Young proposition, including absolute summability. -/
theorem fourierYoung_with_factorization_candidate :
    Targets.FourierYoung ∧ Targets.FourierFactorization ∧
    (∀ (d : ℕ) (h : ℝ) (p q r : ℝ≥0∞), 0 < h → Targets.YoungAdmissible p q r →
      ∀ f g : Seq d, SeqMem h p f → SeqMem h q g →
        ∀ z, Summable (fun m => ‖f m * g (z-m)‖)) := by
  refine ⟨fourierYoung_candidate, fourierFactorization_candidate, ?_⟩
  intro d h p q r hh ha f g hf hg z
  simpa [hartleyPreimage] using young_absolute_signed h hh p q r ha f g hf hg z (0 : Fin 4)

/-- All clauses of the even-kernel lemma. -/
theorem evenKernel_with_transform_candidate : Targets.EvenKernel ∧
    (∀ (d : ℕ) (h : ℝ) (k f : Seq d), 0 < h → SeqMem h 1 k → SeqMem h 1 f →
      reflect k = k → ∀ y, jointHartley h (convF h k f) y = fourier h k y * jointHartley h f y) := by
  refine ⟨evenKernel_candidate, ?_⟩
  intro d h k f hh hk hf he y
  exact even_kernel_transform h hh k f hk hf he y

end Hartley
