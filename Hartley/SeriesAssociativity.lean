import Hartley.UniformTransforms

open scoped BigOperators ENNReal
open MeasureTheory
namespace Hartley

/-- Absolute double summability for the associativity proof, using boundedness
of the third coefficient sequence. -/
theorem assoc_double_summable {X : Type*} [AddCommGroup X] (f g k : X → ℂ)
    (hf : Summable (fun x => ‖f x‖)) (hg : Summable (fun x => ‖g x‖))
    (C : ℝ) (hk : ∀ x, ‖k x‖ ≤ C) (z : X) :
    Summable (fun xy : X × X => ‖(f xy.1 * g xy.2) * k (z-xy.1-xy.2)‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    ((product_norm_summable f g hf hg).mul_right C)
  intro xy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hk _) (norm_nonneg _)

/-- Associativity of the unweighted series. Reindex the complete double sum,
not an unsupported exchange of possibly conditionally convergent series. -/
theorem convolution_assoc_sum {X : Type*} [AddCommGroup X] (f g k : X → ℂ)
    (hf : Summable (fun x => ‖f x‖)) (hg : Summable (fun x => ‖g x‖))
    (C : ℝ) (hk : ∀ x, ‖k x‖ ≤ C) (z : X) :
    (∑' t, (∑' x, f x * g (t-x)) * k (z-t)) =
      ∑' x, f x * (∑' y, g y * k (z-x-y)) := by
  let A : X × X → ℂ := fun xy => (f xy.1 * g xy.2) * k (z-xy.1-xy.2)
  have ha : Summable A := (assoc_double_summable f g k hf hg C hk z).of_norm
  have hb : Summable (A ∘ sumCoordinates X) := (sumCoordinates X).summable_iff.mpr ha
  have E (t x : X) : (A ∘ sumCoordinates X) (t,x) = (f x * g (t-x)) * k (z-t) := by
    change (f x * g (t-x)) * k (z-x-(t-x)) = _
    rw [show z-x-(t-x) = z-t by abel]
  calc
    _ = ∑' t, ∑' x, (A ∘ sumCoordinates X) (t,x) := by
      apply tsum_congr
      intro t
      simp only [E, tsum_mul_right]
    _ = ∑' tx : X × X, (A ∘ sumCoordinates X) tx := hb.tsum_prod.symm
    _ = ∑' xy : X × X, A xy := (sumCoordinates X).tsum_eq A
    _ = ∑' x, ∑' y, A (x,y) := ha.tsum_prod
    _ = _ := by
      apply tsum_congr
      intro x
      simp only [A, mul_assoc, tsum_mul_left]

/-- Associativity with the original normalization h^d at each convolution. -/
theorem convF_assoc_series {d : ℕ} (h : ℝ) (hh : 0 < h) (f g k : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) (hk : SeqMem h 1 k) :
    convF h (convF h f g) k = convF h f (convF h g k) := by
  have hs := seqMem_one_summable h hh k hk
  have HB (x : Lattice d) : ‖k x‖ ≤ ∑' n, ‖k n‖ :=
    hs.le_tsum x (fun n hn => norm_nonneg _)
  funext z
  have H := convolution_assoc_sum f g k (seqMem_one_summable h hh f hf)
    (seqMem_one_summable h hh g hg) _ HB z
  unfold convF
  have L : (fun t : Lattice d => ((h : ℂ)^d * (∑' x, f x * g (t-x))) * k (z-t)) =
      (fun t => (h : ℂ)^d * ((∑' x, f x * g (t-x)) * k (z-t))) := by
    funext t; ring
  have R : (fun x : Lattice d => f x * ((h : ℂ)^d * (∑' y, g y * k (z-x-y)))) =
      (fun x => (h : ℂ)^d * (f x * (∑' y, g y * k (z-x-y)))) := by
    funext x; ring
  rw [L, R, tsum_mul_left, tsum_mul_left, H]

/-- The algebra laws are now connected to the actual weighted convolution. -/
theorem fourierAlgebraLaws_candidate : Targets.FourierAlgebraLaws := by
  intro d h hh
  refine ⟨?_, ?_, ?_⟩
  · intro f g k hf hg hk
    exact convF_assoc_series h hh f g k hf hg hk
  · intro f g hf hg
    exact convF_comm_series h f g
  · intro f hf
    exact ⟨convF_delta_left h hh f, convF_delta_right h hh f⟩

/-- Mass multiplicativity, including complex-valued inputs, follows from
factorization at the zero frequency. This does not yet assert positivity. -/
theorem fourier_zero_mass {d : ℕ} (h : ℝ) (f : Seq d) :
    fourier h f 0 = (h : ℂ)^d * ∑' n, f n := by
  simp [fourier, phase, fourierKernel]

theorem convF_mass {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) :
    (h : ℂ)^d * (∑' n, convF h f g n) =
      ((h : ℂ)^d * ∑' n, f n) * ((h : ℂ)^d * ∑' n, g n) := by
  simpa only [fourier_zero_mass] using
    fourier_convolution_factorization h hh f g hf hg (0 : Frequency d)

end Hartley
