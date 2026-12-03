import Hartley.HYTransfer
import Hartley.PDEConsequences

open MeasureTheory
open scoped BigOperators ENNReal
namespace Hartley

/-- Nonnegative means genuinely real and nonnegative, as in the paper. -/
def RealNonnegativeSeq {d : ℕ} (f : Seq d) : Prop :=
  ∀ n, 0 ≤ (f n).re ∧ (f n).im = 0

theorem realNonnegative_cast_candidate {d : ℕ} (f : Seq d) (hf : RealNonnegativeSeq f) (n : Lattice d) :
    ((f n).re : ℂ) = f n := by
  apply Complex.ext <;> simp [(hf n).2]

theorem realNonnegative_norm_candidate {d : ℕ} (f : Seq d) (hf : RealNonnegativeSeq f) (n : Lattice d) :
    ‖f n‖ = (f n).re := by
  rw [← realNonnegative_cast_candidate f hf n,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf n).1]

/-- Nonnegative real convolution remains nonnegative, for actual infinite
sequences. The real series is identified with the complex series. -/
theorem convF_nonnegative_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : RealNonnegativeSeq f) (hg : RealNonnegativeSeq g) : RealNonnegativeSeq (convF h f g) := by
  intro n
  have E : (fun m => f m*g (n-m)) = fun m => (((f m).re*(g (n-m)).re : ℝ) : ℂ) := by
    funext m
    rw [Complex.ofReal_mul,realNonnegative_cast_candidate f hf,realNonnegative_cast_candidate g hg]
  have T : (∑' m, (((f m).re*(g (n-m)).re : ℝ) : ℂ)) = ((∑' m, (f m).re*(g (n-m)).re : ℝ) : ℂ) := by
    first | exact Complex.ofReal_tsum.symm | exact?
  unfold convF
  rw [E,T,← Complex.ofReal_pow,← Complex.ofReal_mul]
  exact ⟨by simpa using mul_nonneg (pow_nonneg hh.le d) (tsum_nonneg (fun m => mul_nonneg (hf m).1 (hg (n-m)).1)),by simp⟩

/-- On the positive cone the complex mass is exactly the weighted l1 norm. -/
theorem positive_mass_norm_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) (hn : RealNonnegativeSeq f) :
    (h : ℂ)^d*(∑' n, f n) = ((seqNorm h 1 f).toReal : ℂ) := by
  have hs := seqMem_one_summable h hh f hf
  have E : (fun n => f n) = fun n => (‖f n‖ : ℂ) := by
    funext n
    rw [realNonnegative_norm_candidate f hn,realNonnegative_cast_candidate f hn]
  have J : (∑' n, (‖f n‖ : ℂ)) = ((∑' n, ‖f n‖ : ℝ) : ℂ) := by
    first | exact Complex.ofReal_tsum.symm | exact?
  rw [seqNorm_one_real_sum h hh f hs,ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hh.le _) (tsum_nonneg (fun n => norm_nonneg _))),Complex.ofReal_mul,Complex.ofReal_pow]
  congr 1
  calc
    ∑' n, f n = ∑' n, (‖f n‖ : ℂ) := by exact congrArg tsum E
    _ = _ := J

/-- Equality in Fourier Young on the positive cone. -/
theorem convF_positive_norm_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) (hfn : RealNonnegativeSeq f) (hgn : RealNonnegativeSeq g) :
    seqNorm h 1 (convF h f g) = seqNorm h 1 f * seqNorm h 1 g := by
  have hm := convF_mem_one h hh f g hf hg
  have H := convF_mass h hh f g hf hg
  rw [positive_mass_norm_candidate h hh f hf hfn,positive_mass_norm_candidate h hh g hg hgn,
    positive_mass_norm_candidate h hh (convF h f g) hm (convF_nonnegative_candidate h hh f g hfn hgn),← Complex.ofReal_mul] at H
  have K := congrArg Complex.re H
  simp only [Complex.ofReal_re] at K
  have E : (seqNorm h 1 (convF h f g)).toReal = (seqNorm h 1 f * seqNorm h 1 g).toReal := by rw [ENNReal.toReal_mul]; exact K
  have J := congrArg ENNReal.ofReal E
  simpa only [ENNReal.ofReal_toReal hm.2.ne, ENNReal.ofReal_toReal (ENNReal.mul_lt_top hf.2.ne hg.2.ne).ne] using J

/-- The normalized unit is exactly the unit frequency multiplier. -/
theorem fourier_delta_zero_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) :
    fourier h (delta h (0 : Lattice d)) = fun _ => 1 := by
  funext y
  have H := joint_delta_zero_transform h hh y
  rw [joint_operator_weighted_l1 h hh _ (delta_mem_one h hh),phi_delta_zero] at H
  exact H

theorem delta_norm_one_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) :
    seqNorm h 1 (delta h (0 : Lattice d)) = 1 := by
  have H : RealNonnegativeSeq (delta h (0 : Lattice d)) := by
    intro n
    by_cases hn : n=0
    · subst n; rw [delta,if_pos rfl,← Complex.ofReal_pow,← Complex.ofReal_inv]; simp [inv_nonneg.mpr (pow_nonneg hh.le d)]
    · simp [delta,hn]
  have J := positive_mass_norm_candidate h hh (delta h (0 : Lattice d)) (delta_mem_one h hh) H
  rw [← fourier_zero_mass h (delta h (0 : Lattice d)),fourier_delta_zero_candidate h hh] at J
  have E := congrArg Complex.re J
  simp only [Complex.one_re,Complex.ofReal_re] at E
  have K := congrArg ENNReal.ofReal E.symm
  simpa only [ENNReal.ofReal_toReal (delta_mem_one (d:=d) h hh).2.ne,ENNReal.ofReal_one] using K

/-- Heat semigroup from the exact transform of each l1 heat kernel. The
Bessel/membership and transform hypotheses are still open, not hidden. -/
theorem heat_semigroup_from_transform_candidate {d : ℕ} (h s t : ℝ) (hh : 0 < h)
    (hs : SeqMem h 1 (heatKernel (d:=d) h s)) (ht : SeqMem h 1 (heatKernel (d:=d) h t))
    (hst : SeqMem h 1 (heatKernel (d:=d) h (s+t)))
    (Fs : fourier h (heatKernel (d:=d) h s) = heatSymbol h s)
    (Ft : fourier h (heatKernel (d:=d) h t) = heatSymbol h t)
    (Fst : fourier h (heatKernel (d:=d) h (s+t)) = heatSymbol h (s+t)) :
    convF h (heatKernel (d:=d) h s) (heatKernel h t) = heatKernel h (s+t) := by
  apply fourier_absolute_injective_candidate h hh _ _ (convF_mem_one h hh _ _ hs ht) hst
  funext y
  rw [fourier_convolution_factorization h hh _ _ hs ht,Fs,Ft,Fst,heat_symbol_semigroup]

end Hartley
