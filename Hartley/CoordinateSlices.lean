import Hartley.MixedNorm

open MeasureTheory
open scoped BigOperators ENNReal
namespace Hartley

/-! Finite support coordinate decomposition for the exact separable
transform. The remaining analytic step is a mixed-measure norm comparison,
not a formal assumption about the optimal constant itself. -/

def headSupport {d : ℕ} (f : FinSeq (d+1)) : Finset ℤ :=
  f.support.image (fun n => n 0)

def tailSupport {d : ℕ} (f : FinSeq (d+1)) : Finset (Lattice d) := by
  classical
  exact f.support.image Fin.tail

theorem cons_head_tail_candidate {A : Type*} {d : ℕ} (x : Fin (d+1) → A) :
    Fin.cons (x 0) (Fin.tail x) = x := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> rfl

theorem cons_pair_injective_candidate {A : Type*} {d : ℕ} :
    Function.Injective (fun x : A × (Fin d → A) =>
      Fin.cons (α := fun _ : Fin (d+1) => A) x.1 x.2) := by
  intro a b E
  change Fin.cons (α := fun _ : Fin (d+1) => A) a.1 a.2 =
    Fin.cons (α := fun _ : Fin (d+1) => A) b.1 b.2 at E
  obtain ⟨h₁, h₂⟩ := Fin.cons_inj.mp E
  exact Prod.ext h₁ h₂

theorem sliceValue_off_candidate {d : ℕ} (f : FinSeq (d+1)) (k : ℤ) (n : Lattice d)
    (hn : n ∉ tailSupport f) : f (Fin.cons k n) = 0 := by
  classical
  by_contra H
  apply hn
  exact Finset.mem_image.mpr ⟨Fin.cons k n, Finsupp.mem_support_iff.mpr H, by funext j; rfl⟩

noncomputable def coordSlice {d : ℕ} (f : FinSeq (d+1)) (k : ℤ) : FinSeq d :=
  (⟨tailSupport f, fun n => f (Fin.cons k n), sliceValue_off_candidate f k⟩ : SupportedInput (Lattice d)).toFinsupp

theorem coordSlice_apply_candidate {d : ℕ} (f : FinSeq (d+1)) (k : ℤ) (n : Lattice d) :
    coordSlice f k n = f (Fin.cons k n) := supported_toFinsupp_apply _ _

theorem coordSlice_zero_candidate {d : ℕ} (f : FinSeq (d+1)) (k : ℤ) (hk : k ∉ headSupport f) :
    coordSlice f k = 0 := by
  classical
  ext n
  rw [coordSlice_apply_candidate]
  by_contra H
  exact hk (Finset.mem_image.mpr ⟨Fin.cons k n, Finsupp.mem_support_iff.mpr H, rfl⟩)

noncomputable def sliceRectangle {d : ℕ} (f : FinSeq (d+1)) : Finset (Lattice (d+1)) := by
  classical
  exact (headSupport f ×ˢ tailSupport f).image (fun x => Fin.cons x.1 x.2)

theorem support_subset_rectangle_candidate {d : ℕ} (f : FinSeq (d+1)) :
    f.support ⊆ sliceRectangle f := by
  classical
  intro n hn
  apply Finset.mem_image.mpr
  refine ⟨(n 0,Fin.tail n), Finset.mem_product.mpr ⟨?_,?_⟩, cons_head_tail_candidate n⟩
  · exact Finset.mem_image.mpr ⟨n,hn,rfl⟩
  · exact Finset.mem_image.mpr ⟨n,hn,rfl⟩

-- Generic rectangular sum lemma works for real norm moments as well as
-- complex transform sums. No assumption that the support is rectangular.
theorem slice_sum_candidate {d : ℕ} {B : Type*} [AddCommMonoid B]
    (f : FinSeq (d+1)) (G : Lattice (d+1) → B)
    (hG : ∀ n ∉ f.support, G n = 0) :
    (∑ n ∈ f.support, G n) = ∑ k ∈ headSupport f, ∑ n ∈ tailSupport f, G (Fin.cons k n) := by
  classical
  calc
    _ = ∑ n ∈ sliceRectangle f, G n := Finset.sum_subset (support_subset_rectangle_candidate f) (fun n _ hn => hG n hn)
    _ = _ := by
      unfold sliceRectangle
      rw [Finset.sum_image (fun a _ b _ E =>
        cons_pair_injective_candidate (A := ℤ) (d := d) E), Finset.sum_product]

theorem sep_kernel_cons_candidate {d : ℕ} (k : ℤ) (n : Lattice d) (t : ℝ) (y : Frequency d) :
    sepKernelOne (Fin.cons k n) (Fin.cons t y) = (cas ((k : ℝ)*t) : ℂ)*sepKernelOne n y := by
  unfold sepKernelOne
  rw [Fin.prod_univ_succ]
  rfl

theorem coordSlice_transform_candidate {d : ℕ} (f : FinSeq (d+1)) (t : ℝ) (y : Frequency d) :
    sepHartley 1 f (Fin.cons t y) =
      ∑ k ∈ headSupport f, sepHartley 1 (coordSlice f k) y * (cas ((k : ℝ)*t) : ℂ) := by
  classical
  rw [sep_finsupp_sum_one, slice_sum_candidate f _ (fun n hn => by simp [(show f n = 0 by simpa [Finsupp.mem_support_iff] using hn)])]
  apply Finset.sum_congr rfl
  intro k hk
  simp_rw [sep_kernel_cons_candidate]
  have H : sepHartley 1 (coordSlice f k) y =
      ∑ n ∈ tailSupport f, f (Fin.cons k n) * sepKernelOne n y := by
    unfold sepHartley
    simp only [Complex.ofReal_one, one_pow, one_mul]
    rw [tsum_eq_sum (s := tailSupport f)]
    · simp [coordSlice_apply_candidate, sepKernelOne]
    · intro n hn
      simp [coordSlice_apply_candidate, sliceValue_off_candidate f k n hn]
  rw [H, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  ring

-- Finite p-moment identity for the coordinate slices, before taking roots.
theorem coordSlice_moment_candidate {d : ℕ} (f : FinSeq (d+1)) (p : ℝ) (hp : 0 < p) :
    (∑ n ∈ f.support, ‖f n‖ ^ p) =
      ∑ k ∈ headSupport f, ∑ n ∈ tailSupport f, ‖coordSlice f k n‖ ^ p := by
  rw [slice_sum_candidate f _ (fun n hn => by simp [(show f n = 0 by simpa [Finsupp.mem_support_iff] using hn), Real.zero_rpow hp.ne'])]
  simp_rw [coordSlice_apply_candidate]

-- The input to the last one-dimensional Hartley transform is an actual
-- finitely supported lattice sequence, not an arbitrary function.
noncomputable def sliceFrequencyInput {d : ℕ} (f : FinSeq (d+1)) (y : Frequency d) : FinSeq 1 := by
  classical
  let S := (headSupport f).image (fun k => (fun _ : Fin 1 => k))
  refine (⟨S, fun n => sepHartley 1 (coordSlice f (n 0)) y, ?_⟩ : SupportedInput (Lattice 1)).toFinsupp
  intro n hn
  have H : n 0 ∉ headSupport f := by
    intro hn0
    apply hn
    refine Finset.mem_image.mpr ⟨n 0, hn0, ?_⟩
    funext j
    rw [show j = 0 from Subsingleton.elim _ _]
  change sepHartley 1 (coordSlice f (n 0)) y = 0
  simp [coordSlice_zero_candidate f (n 0) H, sepHartley]

theorem sliceFrequencyInput_apply_candidate {d : ℕ} (f : FinSeq (d+1)) (y : Frequency d) (n : Lattice 1) :
    sliceFrequencyInput f y n = sepHartley 1 (coordSlice f (n 0)) y := by
  exact supported_toFinsupp_apply _ _

theorem constantOne_index_injective_candidate : Function.Injective (fun k : ℤ => (fun _ : Fin 1 => k)) := by
  intro k j E
  exact congrFun E 0

theorem sliceFrequencyInput_transform_candidate {d : ℕ} (f : FinSeq (d+1)) (t : ℝ) (y : Frequency d) :
    jointHartley 1 (sliceFrequencyInput f y) (fun _ => t) = sepHartley 1 f (Fin.cons t y) := by
  classical
  rw [coordSlice_transform_candidate]
  unfold jointHartley
  simp only [Complex.ofReal_one, one_pow, one_mul]
  rw [tsum_eq_sum (s := (headSupport f).image (fun k => (fun _ : Fin 1 => k)))]
  · rw [Finset.sum_image (fun k _ j _ E => constantOne_index_injective_candidate E)]
    simp [sliceFrequencyInput_apply_candidate, phase]
  · intro n hn
    have H : n 0 ∉ headSupport f := by
      intro hn0
      exact hn (Finset.mem_image.mpr ⟨n 0, hn0, by
        funext j
        rw [show j = 0 from Subsingleton.elim _ _]⟩)
    simp [sliceFrequencyInput_apply_candidate, coordSlice_zero_candidate f _ H, sepHartley]

theorem sliceFrequencyInput_norm_candidate {d : ℕ} (f : FinSeq (d+1)) (y : Frequency d)
    (p : ℝ≥0∞) (hp : p ≠ 0) (ht : p ≠ ⊤) :
    seqNorm 1 p (sliceFrequencyInput f y) =
      ENNReal.ofReal ((∑ k ∈ headSupport f, ‖sepHartley 1 (coordSlice f k) y‖ ^ p.toReal) ^ (1/p.toReal)) := by
  classical
  rw [seqNorm_finite_real ((headSupport f).image (fun k => (fun _ : Fin 1 => k))) _ p hp ht]
  · rw [Finset.sum_image (fun k _ j _ E => constantOne_index_injective_candidate E)]
    simp [sliceFrequencyInput_apply_candidate]
  · intro n hn
    have H : n 0 ∉ headSupport f := by
      intro hn0
      exact hn (Finset.mem_image.mpr ⟨n 0,hn0,by
        funext j
        rw [show j = 0 from Subsingleton.elim _ _]⟩)
    simp [sliceFrequencyInput_apply_candidate, coordSlice_zero_candidate f _ H, sepHartley]

end Hartley
