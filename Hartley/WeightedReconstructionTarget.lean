import Hartley.ResidueSharpness

open MeasureTheory
open scoped BigOperators ENNReal
namespace Hartley

/-- Finite supremum, equivalent to the counting L-infinity norm and the
probability-normalized finite L-infinity norm. -/
noncomputable def finiteSupNorm {X : Type*} (E : X → ℂ) : ℝ≥0∞ :=
  ⨆ k : X, ENNReal.ofReal ‖E k‖

theorem finiteSupNorm_count_candidate {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (E : X → ℂ) :
    finiteSupNorm E = eLpNorm E ⊤ Measure.count := by
  rw [count_norm_top]
  simp only [finiteSupNorm, ofReal_norm_eq_enorm]

theorem finiteSupNorm_le_candidate {X : Type*} (E : X → ℂ) (δ : ℝ) (hδ : 0 ≤ δ) :
    finiteSupNorm E ≤ ENNReal.ofReal δ ↔ ∀ k, ‖E k‖ ≤ δ := by
  constructor
  · intro H k
    exact (ENNReal.ofReal_le_ofReal_iff hδ).mp ((le_iSup (fun k => ENNReal.ofReal ‖E k‖) k).trans H)
  · intro H
    exact iSup_le (fun k => ENNReal.ofReal_le_ofReal (H k))

theorem finiteSupNorm_weighted_candidate {X : Type*} [Fintype X] [Nonempty X]
    (A : X → X → ℝ) (b : X → ℝ) (hb : ∀ k, 0 ≤ b k) :
    (⨆ E : {E : X → ℂ // ∀ k, ‖E k‖ ≤ b k}, finiteSupNorm (finiteInverse A E.val)) =
      ⨆ n : X, ENNReal.ofReal ((Fintype.card X : ℝ)⁻¹ * rowBound (A n) b) := by
  classical
  obtain ⟨n,hm,hup,E,hE,heq⟩ := finiteInverse_weighted_exact A b hb
  apply le_antisymm
  · apply iSup_le
    intro e
    apply iSup_le
    intro i
    exact (ENNReal.ofReal_le_ofReal (hup e.val e.property i)).trans
      (le_iSup (fun j : X => ENNReal.ofReal ((Fintype.card X : ℝ)⁻¹ * rowBound (A j) b)) n)
  · apply iSup_le
    intro i
    have H := le_iSup (fun e : {E : X → ℂ // ∀ k, ‖E k‖ ≤ b k} =>
      finiteSupNorm (finiteInverse A e.val)) ⟨E,hE⟩
    have Hn := le_iSup (fun j => ENNReal.ofReal ‖finiteInverse A E j‖) n
    rw [heq] at Hn
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hm i)
      (inv_nonneg.mpr (Nat.cast_nonneg _)))).trans (Hn.trans H)

/-- A positive constant rescaling of the counting measure leaves the
finite infinity norm unchanged, including the probability normalization. -/
theorem finiteSupNorm_probability_candidate {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (E : X → ℂ) :
    finiteSupNorm E = eLpNorm E ⊤ ((Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count) := by
  have H : ((Fintype.card X : ℝ≥0∞)⁻¹) ≠ 0 := by simp
  rw [eLpNorm_smul_measure_of_ne_zero H]
  simpa using finiteSupNorm_count_candidate E

/-- The actual spatial supremum of every sparse reconstruction obeys the
bound for a kernel with uniform modulus bound M. -/
theorem finiteSparse_sup_upper_candidate {X : Type*} [Fintype X] [Nonempty X]
    (A : X → X → ℝ) (E : X → ℂ) (S : Finset X) (s : ℕ) (M δ : ℝ)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hA : ∀ n k, |A n k| ≤ M)
    (hS : S.card ≤ s) (hE : finiteSupNorm E ≤ ENNReal.ofReal δ) (hz : ∀ k ∉ S, E k = 0) :
    finiteSupNorm (finiteInverse A E) ≤ ENNReal.ofReal ((Fintype.card X : ℝ)⁻¹ * ((s : ℝ)*M*δ)) := by
  apply iSup_le
  intro n
  apply ENNReal.ofReal_le_ofReal
  refine (finiteInverse_sparse A E S M δ hM hδ hA ((finiteSupNorm_le_candidate E δ hδ).1 hE) hz n).trans ?_
  have H : (S.card : ℝ) ≤ s := by exact_mod_cast hS
  gcongr

/-- An attaining row plus the universal upper bound yields equality of the
actual spatial supremum, not merely an estimate at one coordinate. -/
theorem finiteSparse_sup_attain_candidate {X : Type*} [Fintype X] [Nonempty X]
    (A : X → X → ℝ) (E : X → ℂ) (S : Finset X) (s : ℕ) (M δ : ℝ) (n : X)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hA : ∀ n k, |A n k| ≤ M)
    (hS : S.card = s) (hE : ∀ k, ‖E k‖ ≤ δ) (hz : ∀ k ∉ S, E k = 0)
    (he : ‖finiteInverse A E n‖ = (Fintype.card X : ℝ)⁻¹ * ((s : ℝ)*M*δ)) :
    finiteSupNorm (finiteInverse A E) = ENNReal.ofReal ((Fintype.card X : ℝ)⁻¹ * ((s : ℝ)*M*δ)) := by
  apply le_antisymm
  · exact finiteSparse_sup_upper_candidate A E S s M δ hM hδ hA hS.le ((finiteSupNorm_le_candidate E δ hδ).2 hE) hz
  · rw [← he]
    exact le_iSup (fun k => ENNReal.ofReal ‖finiteInverse A E k‖) n

/-- Independently stated weighted reconstruction proposition. The sharpness
ranges are L/4 and L/4^d written without division: m=8*l, dimension d+1.
The support bound is expressed by existence of a containing set of size s. -/
def Targets.WeightedReconstructionAll : Prop :=
  (∀ (m d : ℕ) [NeZero m] (b : Grid m d → ℝ), (∀ k, 0 ≤ b k) →
    (⨆ E : {E : Grid m d → ℂ // ∀ k, ‖E k‖ ≤ b k}, finiteSupNorm (finiteInverse finiteJointKernel E.val)) =
      (⨆ n : Grid m d, ENNReal.ofReal ((Fintype.card (Grid m d) : ℝ)⁻¹ * rowBound (finiteJointKernel n) b)) ∧
    (⨆ E : {E : Grid m d → ℂ // ∀ k, ‖E k‖ ≤ b k}, finiteSupNorm (finiteInverse finiteSepKernel E.val)) =
      (⨆ n : Grid m d, ENNReal.ofReal ((Fintype.card (Grid m d) : ℝ)⁻¹ * rowBound (finiteSepKernel n) b))) ∧
  (∀ (m d s : ℕ) [NeZero m] (E : Grid m d → ℂ) (S : Finset (Grid m d)) (δ : ℝ),
    0 ≤ δ → S.card ≤ s → (∀ k ∉ S, E k = 0) → finiteSupNorm E ≤ ENNReal.ofReal δ →
    finiteSupNorm (finiteInverse finiteJointKernel E) ≤ ENNReal.ofReal ((Fintype.card (Grid m d) : ℝ)⁻¹ * ((s : ℝ)*Real.sqrt 2*δ)) ∧
    finiteSupNorm (finiteInverse finiteSepKernel E) ≤ ENNReal.ofReal ((Fintype.card (Grid m d) : ℝ)⁻¹ * ((s : ℝ)*(Real.sqrt 2)^d*δ))) ∧
  (∀ (l d s : ℕ) [NeZero (8*l)] (δ : ℝ), 0 < l → 0 ≤ δ → s ≤ (2*l)*(8*l)^d →
    ∃ (E : Grid (8*l) (d+1) → ℂ) (S : Finset (Grid (8*l) (d+1))),
      S.card = s ∧ (∀ k ∉ S, E k = 0) ∧ finiteSupNorm E ≤ ENNReal.ofReal δ ∧
      finiteSupNorm (finiteInverse finiteJointKernel E) = ENNReal.ofReal ((Fintype.card (Grid (8*l) (d+1)) : ℝ)⁻¹ * ((s : ℝ)*Real.sqrt 2*δ))) ∧
  (∀ (l d s : ℕ) [NeZero (8*l)] (δ : ℝ), 0 < l → 0 ≤ δ → s ≤ (2*l)^d →
    ∃ (E : Grid (8*l) d → ℂ) (S : Finset (Grid (8*l) d)),
      S.card = s ∧ (∀ k ∉ S, E k = 0) ∧ finiteSupNorm E ≤ ENNReal.ofReal δ ∧
      finiteSupNorm (finiteInverse finiteSepKernel E) = ENNReal.ofReal ((Fintype.card (Grid (8*l) d) : ℝ)⁻¹ * ((s : ℝ)*(Real.sqrt 2)^d*δ)))

theorem weightedReconstructionAll_candidate : Targets.WeightedReconstructionAll := by
  refine ⟨?_,?_,?_,?_⟩
  · intro m d _ b hb
    exact ⟨finiteSupNorm_weighted_candidate finiteJointKernel b hb, finiteSupNorm_weighted_candidate finiteSepKernel b hb⟩
  · intro m d s _ E S δ hδ hS hz hE
    exact ⟨finiteSparse_sup_upper_candidate finiteJointKernel E S s _ δ (Real.sqrt_nonneg _) hδ finiteJoint_abs_bound hS hE hz,
      finiteSparse_sup_upper_candidate finiteSepKernel E S s _ δ (by positivity) hδ finiteSep_abs_bound hS hE hz⟩
  · intro l d s _ δ hl hδ hs
    obtain ⟨E,S,hS,hz,hE,he⟩ := joint_sparse_sharp_residue_candidate l d s hl hs δ hδ
    exact ⟨E,S,hS,hz,(finiteSupNorm_le_candidate E δ hδ).2 hE,
      finiteSparse_sup_attain_candidate finiteJointKernel E S s _ δ _ (Real.sqrt_nonneg _) hδ finiteJoint_abs_bound hS hE hz he⟩
  · intro l d s _ δ hl hδ hs
    obtain ⟨E,S,hS,hz,hE,he⟩ := sep_sparse_sharp_residue_candidate l d s hl hs δ hδ
    exact ⟨E,S,hS,hz,(finiteSupNorm_le_candidate E δ hδ).2 hE,
      finiteSparse_sup_attain_candidate finiteSepKernel E S s _ δ _ (by positivity) hδ finiteSep_abs_bound hS hE hz he⟩

example : Targets.WeightedReconstructionAll := weightedReconstructionAll_candidate

end Hartley
