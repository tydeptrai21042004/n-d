import Hartley.ReflectionEnergy

open scoped BigOperators ENNReal
open MeasureTheory
namespace Hartley

/-- The inverse mixture also preserves absolute summability. -/
theorem unmix_summable_norm {X : Type*} (r : X → X) (hr : Function.Involutive r)
    (f : X → ℂ) (hf : Summable (fun x => ‖f x‖)) : Summable (fun x => ‖unmix r f x‖) := by
  have hr' : Summable (fun x => ‖f (r x)‖) := (involutionEquiv r hr).summable_iff.mpr hf
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    ((hf.mul_left ‖b‖).add (hr'.mul_left ‖a‖))
  intro x
  simpa only [unmix, norm_mul] using norm_add_le (b * f x) (a * f (r x))

theorem fold_summable_norm {J X : Type*} (F : J → (X → ℂ) → X → ℂ)
    (hF : ∀ j f, Summable (fun x => ‖f x‖) → Summable (fun x => ‖F j f x‖))
    (l : List J) (f : X → ℂ) (hf : Summable (fun x => ‖f x‖)) :
    Summable (fun x => ‖(l.foldl (fun g j => F j g) f) x‖) := by
  induction l generalizing f with
  | nil => exact hf
  | cons j l ih =>
    rw [List.foldl_cons]
    exact ih (F j f) (hF j f hf)

theorem summable_seqMem_one {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : Summable (fun n => ‖f n‖)) : SeqMem h 1 f := by
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  change seqNorm h 1 f < ⊤
  rw [seqNorm_one_real_sum h hh f hf]
  exact ENNReal.ofReal_lt_top

theorem tensor_mem_one {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) (hf : SeqMem h 1 f) :
    SeqMem h 1 (tensorPhi f) := by
  apply summable_seqMem_one h hh
  unfold tensorPhi
  exact fold_summable_norm (fun j => mix (flip j))
    (fun j g hg => mix_summable_norm (flip j) (flip_involutive j) g hg) _ f
    (seqMem_one_summable h hh f hf)

theorem tensorInv_mem_one {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) (hf : SeqMem h 1 f) :
    SeqMem h 1 (tensorPhiInv f) := by
  apply summable_seqMem_one h hh
  unfold tensorPhiInv
  exact fold_summable_norm (fun j => unmix (flip j))
    (fun j g hg => unmix_summable_norm (flip j) (flip_involutive j) g hg) _ f
    (seqMem_one_summable h hh f hf)

theorem phi_mem_one {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) (hf : SeqMem h 1 f) :
    SeqMem h 1 (phi f) :=
  summable_seqMem_one h hh _ (mix_summable_norm Neg.neg neg_neg f (seqMem_one_summable h hh f hf))

theorem phiInv_mem_one {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) (hf : SeqMem h 1 f) :
    SeqMem h 1 (phiInv f) :=
  summable_seqMem_one h hh _ (unmix_summable_norm Neg.neg neg_neg f (seqMem_one_summable h hh f hf))

theorem convSep_mem_one {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) : SeqMem h 1 (convSep h f g) :=
  tensorInv_mem_one h hh _ (convF_mem_one h hh _ _ (tensor_mem_one h hh f hf) (tensor_mem_one h hh g hg))

/-- The separable convolution factorization on the original weighted l1 domain. -/
theorem separable_convolution_factorization {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) (y : Frequency d) :
    sepHartley h (convSep h f g) y = sepHartley h f y * sepHartley h g y := by
  have hs (v : Seq d) (hv : SeqMem h 1 v) := sep_operator_l1 h v (seqMem_one_summable h hh v hv)
  rw [hs _ (convSep_mem_one h hh f g hf hg), hs f hf, hs g hg]
  unfold convSep
  rw [tensor_inverse']
  exact fourier_convolution_factorization h hh _ _ (tensor_mem_one h hh f hf) (tensor_mem_one h hh g hg) y

/-- Pointwise scaling of the actual physical frequency, before measure substitution. -/
theorem phase_physical_scale {d : ℕ} (h : ℝ) (n : Lattice d) (y : Frequency d) :
    phase h n y = phase 1 n (fun j => h * y j) := by
  unfold phase
  simp only [one_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj; ring

theorem fourier_physical_scale {d : ℕ} (h : ℝ) (f : Seq d) (y : Frequency d) :
    fourier h f y = (h : ℂ)^d * fourier 1 f (fun j => h * y j) := by
  unfold fourier
  simp only [Complex.ofReal_one, one_pow, one_mul]
  congr 1
  apply tsum_congr
  intro n
  rw [phase_physical_scale h n y]

theorem joint_physical_scale {d : ℕ} (h : ℝ) (f : Seq d) (y : Frequency d) :
    jointHartley h f y = (h : ℂ)^d * jointHartley 1 f (fun j => h * y j) := by
  unfold jointHartley
  simp only [Complex.ofReal_one, one_pow, one_mul]
  congr 1
  apply tsum_congr
  intro n
  rw [phase_physical_scale h n y]

theorem sep_physical_scale {d : ℕ} (h : ℝ) (f : Seq d) (y : Frequency d) :
    sepHartley h f y = (h : ℂ)^d * sepHartley 1 f (fun j => h * y j) := by
  unfold sepHartley
  simp only [Complex.ofReal_one, one_pow, one_mul]
  congr 1
  apply tsum_congr
  intro n
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have E : h * (n j : ℝ) * y j = (n j : ℝ) * (h * y j) := by ring
  rw [E]

end Hartley
