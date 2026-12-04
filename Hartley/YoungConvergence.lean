import Hartley.SequenceEmbedding

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
namespace Hartley

/-- The norm on counting measure is invariant under any bijection, including
all four changes of variable in the direct Hartley convolution. -/
theorem count_norm_equiv {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] (f : X → ℂ) (e : X ≃ X) (p : ℝ≥0∞) (hp : p ≠ 0) :
    eLpNorm (fun x => f (e x)) p Measure.count = eLpNorm f p Measure.count := by
  by_cases ht : p = ⊤
  · subst p
    rw [count_norm_top, count_norm_top]
    apply le_antisymm
    · exact iSup_le fun x => le_iSup (fun y => ‖f y‖ₑ) (e x)
    · apply iSup_le
      intro y
      obtain ⟨x,rfl⟩ := e.surjective y
      exact le_iSup (fun x => ‖f (e x)‖ₑ) x
  · rw [count_norm_formula _ p hp ht (count_aeStronglyMeasurable _),
      count_norm_formula _ p hp ht (count_aeStronglyMeasurable _)]
    exact congrArg (fun u : ℝ≥0∞ => u ^ (1 / p.toReal))
      (e.tsum_eq (fun x => ‖f x‖ₑ ^ p.toReal))

/-- The second exponent embeds in the conjugate of the first. -/
theorem young_conjugate_ge (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r) :
    q ≤ Targets.conjExp p ∧ ENNReal.HolderConjugate p (Targets.conjExp p) := by
  have hp : p⁻¹ ≤ 1 := by simpa using (ENNReal.inv_le_inv.mpr ha.1)
  have hsum : 1 ≤ q⁻¹ + p⁻¹ := by
    rw [add_comm, ha.2.2.2]
    exact le_self_add
  constructor
  · unfold Targets.conjExp
    rw [← ENNReal.inv_le_inv, inv_inv]
    exact tsub_le_iff_right.mpr hsum
  · refine ⟨?_⟩
    unfold Targets.conjExp
    rw [inv_inv, add_comm, tsub_add_cancel_of_le hp, inv_one]

/-- Hölder on counting measure gives absolute convergence for the product
of any admissible inputs after an arbitrary bijective reindexing. -/
theorem young_absolute_equiv {d : ℕ} (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞)
    (ha : Targets.YoungAdmissible p q r) (f g : Seq d)
    (hf : SeqMem h p f) (hg : SeqMem h q g) (e : Lattice d ≃ Lattice d) :
    Summable (fun m => ‖f m * g (e m)‖) := by
  have hp : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.1)
  have hq : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.2.1)
  obtain ⟨hle,hconj⟩ := young_conjugate_ge p q r ha
  letI : ENNReal.HolderConjugate p (Targets.conjExp p) := hconj
  have hf1 : MemLp f p Measure.count := by
    simpa [SeqMem,latticeMeasure] using seqMem_one_of_weight h hh p f hf
  have hg1 : MemLp g q Measure.count := by
    simpa [SeqMem,latticeMeasure] using seqMem_one_of_weight h hh q g hg
  have hg2 : MemLp (fun m => g (e m)) (Targets.conjExp p) Measure.count := by
    refine ⟨count_aeStronglyMeasurable _, ?_⟩
    apply lt_of_le_of_lt (counting_embedding _ q (Targets.conjExp p) hq hle)
    rw [count_norm_equiv g e q hq]
    exact hg1.2
  have hprod : MemLp (fun m => f m * g (e m)) 1 Measure.count := hg2.mul' hf1
  have hprod' : SeqMem 1 1 (fun m => f m * g (e m)) := by
    simpa [SeqMem,latticeMeasure] using hprod
  exact seqMem_one_summable 1 (by norm_num) _ hprod'

/-- Explicit affine bijections for all signed convolution preimages. -/
def preimageEquiv {X : Type*} [AddCommGroup X] (j : Fin 4) (z : X) : X ≃ X where
  toFun x := hartleyPreimage j x z
  invFun y := if j = 0 then z-y else if j = 1 then y+z else if j = 2 then y-z else -z-y
  left_inv := by
    intro x
    fin_cases j <;> simp [hartleyPreimage]
  right_inv := by
    intro x
    fin_cases j <;> simp [hartleyPreimage]

/-- Each of the four original Hartley convolution terms converges absolutely
for the full Young domain; there is no finite-support assumption. -/
theorem young_absolute_signed {d : ℕ} (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞)
    (ha : Targets.YoungAdmissible p q r) (f g : Seq d)
    (hf : SeqMem h p f) (hg : SeqMem h q g) (z : Lattice d) (j : Fin 4) :
    Summable (fun x => ‖f x * g (hartleyPreimage j x z)‖) :=
  young_absolute_equiv h hh p q r ha f g hf hg (preimageEquiv j z)

/-- Absolute convergence for ordinary Fourier convolution. -/
theorem young_absolute_fourier {d : ℕ} (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞)
    (ha : Targets.YoungAdmissible p q r) (f g : Seq d)
    (hf : SeqMem h p f) (hg : SeqMem h q g) (z : Lattice d) :
    Summable (fun x => f x * g (z-x)) := by
  have H := young_absolute_signed h hh p q r ha f g hf hg z (0 : Fin 4)
  exact Summable.of_norm (by simpa [hartleyPreimage] using H)

/-- A finite coefficient sum of absolutely convergent series is summable. -/
theorem signed_summand_summable {d : ℕ} (h : ℝ) (hh : 0 < h) (p q r : ℝ≥0∞)
    (ha : Targets.YoungAdmissible p q r) (f g : Seq d)
    (hf : SeqMem h p f) (hg : SeqMem h q g) (c : Fin 4 → ℂ) (z : Lattice d) :
    Summable (fun x => f x * ∑ j : Fin 4, g (hartleyPreimage j x z) * c j) := by
  simp only [Finset.mul_sum, ← mul_assoc]
  have H (j : Fin 4) : Summable (fun x => f x * g (hartleyPreimage j x z) * c j) :=
    ((young_absolute_signed h hh p q r ha f g hf hg z j).of_norm).mul_right (c j)
  have Hsum (s : Finset (Fin 4)) : Summable (fun x => ∑ j ∈ s, f x * g (hartleyPreimage j x z) * c j) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact summable_zero
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (H j).add ih
  exact Hsum Finset.univ

end Hartley
