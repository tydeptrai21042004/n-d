import Hartley.Algebra

open scoped BigOperators ENNReal
open MeasureTheory
namespace Hartley

abbrev Lattice (d : ℕ) := Fin d → ℤ
abbrev Frequency (d : ℕ) := Fin d → ℝ
abbrev Seq (d : ℕ) := Lattice d → ℂ
abbrev FinSeq (d : ℕ) := Lattice d →₀ ℂ

noncomputable def latticeMeasure (d : ℕ) (h : ℝ) : Measure (Lattice d) :=
  ENNReal.ofReal (h ^ d) • Measure.count

noncomputable def box (d : ℕ) (h : ℝ) : Set (Frequency d) :=
  Set.Icc (fun _ => -Real.pi / h) (fun _ => Real.pi / h)

noncomputable def freqMeasure (d : ℕ) (h : ℝ) : Measure (Frequency d) :=
  ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) • volume.restrict (box d h)

noncomputable def seqNorm {d : ℕ} (h : ℝ) (p : ℝ≥0∞) (f : Seq d) : ℝ≥0∞ :=
  eLpNorm f p (latticeMeasure d h)

noncomputable def freqNorm {d : ℕ} (h : ℝ) (p : ℝ≥0∞) (f : Frequency d → ℂ) : ℝ≥0∞ :=
  eLpNorm f p (freqMeasure d h)

def SeqMem {d : ℕ} (h : ℝ) (p : ℝ≥0∞) (f : Seq d) : Prop :=
  MemLp f p (latticeMeasure d h)

noncomputable def phase {d : ℕ} (h : ℝ) (n : Lattice d) (y : Frequency d) : ℝ :=
  h * ∑ j, (n j : ℝ) * y j

noncomputable def delta {d : ℕ} (h : ℝ) (m : Lattice d) : Seq d :=
  fun n => if n = m then ((h : ℂ) ^ d)⁻¹ else 0

def flip {d : ℕ} (j : Fin d) (n : Lattice d) : Lattice d :=
  fun k => if k = j then -(n k) else n k

theorem flip_involutive {d : ℕ} (j : Fin d) : Function.Involutive (flip j) := by
  intro n
  funext k
  by_cases hk : k = j <;> simp [flip, hk]

theorem flip_comm {d : ℕ} (j k : Fin d) (n : Lattice d) :
    flip j (flip k n) = flip k (flip j n) := by
  by_cases hjk : j = k
  · subst k
    rfl
  · funext i
    by_cases hij : i = j
    · subst i
      simp [flip, hjk]
    · by_cases hik : i = k
      · subst i
        simp [flip, Ne.symm hjk]
      · simp [flip, hij, hik]

noncomputable def reflect {d : ℕ} (f : Seq d) : Seq d := fun n => f (-n)

noncomputable def phi {d : ℕ} : Seq d → Seq d := mix Neg.neg
noncomputable def phiInv {d : ℕ} : Seq d → Seq d := unmix Neg.neg

theorem phi_inverse {d : ℕ} (f : Seq d) : phiInv (phi f) = f :=
  unmix_mix Neg.neg (fun n => neg_neg n) f

theorem phi_inverse' {d : ℕ} (f : Seq d) : phi (phiInv f) = f :=
  mix_unmix Neg.neg (fun n => neg_neg n) f

theorem phiInv_sq {d : ℕ} (f : Seq d) : phiInv (phiInv f) = reflect f :=
  unmix_squared Neg.neg (fun n => neg_neg n) f

noncomputable def phiEquiv (d : ℕ) : Seq d ≃ Seq d where
  toFun := phi
  invFun := phiInv
  left_inv := phi_inverse
  right_inv := phi_inverse'

/-- Coordinatewise product of reflection mixtures. -/
noncomputable def tensorPhi {d : ℕ} (f : Seq d) : Seq d :=
  (List.ofFn (fun j : Fin d => j)).foldl (fun g j => mix (flip j) g) f

noncomputable def tensorPhiInv {d : ℕ} (f : Seq d) : Seq d :=
  (List.ofFn (fun j : Fin d => j)).reverse.foldl (fun g j => unmix (flip j) g) f

noncomputable def fourierKernel (θ : ℝ) : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)

/-- Series formulas: use on ℓ¹ or with an explicit summability proof. -/
noncomputable def fourier {d : ℕ} (h : ℝ) (f : Seq d) (y : Frequency d) : ℂ :=
  (h : ℂ) ^ d * ∑' n, f n * fourierKernel (phase h n y)

noncomputable def jointHartley {d : ℕ} (h : ℝ) (f : Seq d) (y : Frequency d) : ℂ :=
  (h : ℂ) ^ d * ∑' n, f n * (cas (phase h n y) : ℂ)

noncomputable def sepHartley {d : ℕ} (h : ℝ) (f : Seq d) (y : Frequency d) : ℂ :=
  (h : ℂ) ^ d * ∑' n, f n * (∏ j, (cas (h * (n j : ℝ) * y j) : ℂ))

noncomputable def inverseFourier {d : ℕ} (h : ℝ) (G : Frequency d → ℂ) (n : Lattice d) : ℂ :=
  ∫ y, G y * fourierKernel (-(phase h n y)) ∂freqMeasure d h

noncomputable def inverseHartley {d : ℕ} (h : ℝ) (G : Frequency d → ℂ) (n : Lattice d) : ℂ :=
  ∫ y, G y * (cas (phase h n y) : ℂ) ∂freqMeasure d h

noncomputable def inverseSep {d : ℕ} (h : ℝ) (G : Frequency d → ℂ) (n : Lattice d) : ℂ :=
  ∫ y, G y * (∏ j, (cas (h * (n j : ℝ) * y j) : ℂ)) ∂freqMeasure d h

noncomputable def fourierPartial {d : ℕ} (h : ℝ) (s : Finset (Lattice d)) (f : Seq d)
    (y : Frequency d) : ℂ := (h : ℂ)^d * ∑ n ∈ s, f n * fourierKernel (phase h n y)

end Hartley
