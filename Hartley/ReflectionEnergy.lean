import Hartley.SeparableOperator

open scoped BigOperators ENNReal
open MeasureTheory
namespace Hartley

/-- Sum the energy of both members of each orbit, then cancel the factor two.
Extended nonnegative sums allow this proof even before square summability. -/
theorem mix_energy_tsum {X : Type*} (r : X → X) (hr : Function.Involutive r)
    (f : X → ℂ) :
    (∑' x, ENNReal.ofReal (Complex.normSq (mix r f x))) =
      ∑' x, ENNReal.ofReal (Complex.normSq (f x)) := by
  let A : X → ℝ≥0∞ := fun x => ENNReal.ofReal (Complex.normSq (mix r f x))
  let B : X → ℝ≥0∞ := fun x => ENNReal.ofReal (Complex.normSq (f x))
  have H : ∀ x, A x + A (r x) = B x + B (r x) := by
    intro x
    unfold A B
    rw [← ENNReal.ofReal_add (Complex.normSq_nonneg _) (Complex.normSq_nonneg _),
      ← ENNReal.ofReal_add (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)]
    congr 1
    simpa only [mix, hr x] using pair_mix_energy (f x) (f (r x))
  have EA : (∑' x, A (r x)) = ∑' x, A x := (involutionEquiv r hr).tsum_eq A
  have EB : (∑' x, B (r x)) = ∑' x, B x := (involutionEquiv r hr).tsum_eq B
  have E : (∑' x, A x + A (r x)) = ∑' x, B x + B (r x) := tsum_congr H
  rw [ENNReal.tsum_add, ENNReal.tsum_add, EA, EB, ← two_mul, ← two_mul] at E
  exact (ENNReal.mul_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp E

/-- Identify the energy integrand with the actual extended squared norm. -/
theorem enorm_rpow_two (z : ℂ) :
    (‖z‖ₑ : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal (Complex.normSq z) := by
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Complex.sq_norm]

/-- Exact weighted l2 isometry of any involutive reflection mixture. -/
theorem mix_seqNorm_two {d : ℕ} (r : Lattice d → Lattice d) (hr : Function.Involutive r)
    (h : ℝ) (hh : 0 < h) (f : Seq d) : seqNorm h 2 (mix r f) = seqNorm h 2 f := by
  rw [lattice_norm_finite h (mix r f) 2 (by norm_num) (by norm_num) hh,
    lattice_norm_finite h f 2 (by norm_num) (by norm_num) hh]
  simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, enorm_rpow_two, mix_energy_tsum r hr f]

theorem unmix_seqNorm_two {d : ℕ} (r : Lattice d → Lattice d) (hr : Function.Involutive r)
    (h : ℝ) (hh : 0 < h) (f : Seq d) : seqNorm h 2 (unmix r f) = seqNorm h 2 f := by
  calc
    _ = seqNorm h 2 (mix r (unmix r f)) := (mix_seqNorm_two r hr h hh _).symm
    _ = _ := by rw [mix_unmix r hr]

theorem tensor_fold_norm_two {d : ℕ} (l : List (Fin d)) (h : ℝ) (hh : 0 < h) (f : Seq d) :
    seqNorm h 2 (l.foldl (fun g j => mix (flip j) g) f) = seqNorm h 2 f := by
  induction l generalizing f with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldl_cons, ih, mix_seqNorm_two (flip j) (flip_involutive j) h hh]

theorem tensor_seqNorm_two {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) :
    seqNorm h 2 (tensorPhi f) = seqNorm h 2 f :=
  tensor_fold_norm_two _ h hh f

theorem tensorInv_seqNorm_two {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) :
    seqNorm h 2 (tensorPhiInv f) = seqNorm h 2 f := by
  calc
    _ = seqNorm h 2 (tensorPhi (tensorPhiInv f)) := (tensor_seqNorm_two h hh _).symm
    _ = _ := by rw [tensor_inverse']

theorem phi_seqNorm_two {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) :
    seqNorm h 2 (phi f) = seqNorm h 2 f := mix_seqNorm_two Neg.neg neg_neg h hh f

theorem phiInv_seqNorm_two {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) :
    seqNorm h 2 (phiInv f) = seqNorm h 2 f := unmix_seqNorm_two Neg.neg neg_neg h hh f

/-- Both invertible reflection operators preserve the manuscript's l2 domain. -/
theorem reflection_mem_two {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) (hf : SeqMem h 2 f) :
    SeqMem h 2 (phi f) ∧ SeqMem h 2 (phiInv f) ∧
    SeqMem h 2 (tensorPhi f) ∧ SeqMem h 2 (tensorPhiInv f) := by
  have mk (g : Seq d) (hg : seqNorm h 2 g = seqNorm h 2 f) : SeqMem h 2 g := by
    refine ⟨(measurable_of_countable g).aestronglyMeasurable, ?_⟩
    change seqNorm h 2 g < ⊤
    rw [hg]
    exact hf.2
  exact ⟨mk _ (phi_seqNorm_two h hh f), mk _ (phiInv_seqNorm_two h hh f),
    mk _ (tensor_seqNorm_two h hh f), mk _ (tensorInv_seqNorm_two h hh f)⟩

end Hartley
