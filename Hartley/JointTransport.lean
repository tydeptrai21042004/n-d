import Hartley.SeparableConvolution
import Hartley.HartleyYoungBound

open scoped BigOperators ENNReal
open MeasureTheory
namespace Hartley

/-- Reflection commutes with the original Fourier convolution, even before
imposing a summability domain: the complete summation index is negated. -/
theorem convF_reflect_both {d : ℕ} (h : ℝ) (f g : Seq d) :
    reflect (convF h f g) = convF h (reflect f) (reflect g) := by
  funext z
  unfold reflect convF
  congr 1
  calc
    (∑' m, f m * g (-z-m)) = ∑' m, f (-m) * g (-z-(-m)) :=
      ((Equiv.neg (Lattice d)).tsum_eq (fun m => f m * g (-z-m))).symm
    _ = _ := by
      apply tsum_congr
      intro m
      rw [show -z-(-m) = -(z-m) by abel]

/-- Explicit bilinearity with all four absolute-summability obligations.
This avoids using distributivity of tsum outside its valid domain. -/
theorem convF_four_expand {d : ℕ} (h : ℝ) (f u g v : Seq d)
    (A B C D : ℂ) (z : Lattice d)
    (h₁ : Summable (fun m => f m * g (z-m)))
    (h₂ : Summable (fun m => f m * v (z-m)))
    (h₃ : Summable (fun m => u m * g (z-m)))
    (h₄ : Summable (fun m => u m * v (z-m))) :
    convF h (fun m => A*f m+B*u m) (fun m => C*g m+D*v m) z =
      A*C*convF h f g z + A*D*convF h f v z +
      B*C*convF h u g z + B*D*convF h u v z := by
  unfold convF
  have E : (fun m : Lattice d => (A*f m+B*u m)*(C*g (z-m)+D*v (z-m))) =
      (fun m => A*C*(f m*g (z-m)) + A*D*(f m*v (z-m)) +
        B*C*(u m*g (z-m)) + B*D*(u m*v (z-m))) := by
    funext m; ring
  rw [E, (((h₁.mul_left (A*C)).add (h₂.mul_left (A*D))).add
    (h₃.mul_left (B*C))).tsum_add (h₄.mul_left (B*D)),
    ((h₁.mul_left (A*C)).add (h₂.mul_left (A*D))).tsum_add (h₃.mul_left (B*C)),
    (h₁.mul_left (A*C)).tsum_add (h₂.mul_left (A*D))]
  simp only [tsum_mul_left]
  ring

/-- The four reflected convolution pairs are summable on the full Young domain. -/
theorem reflected_pairs_summable {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r)
    (f g : Seq d) (hf : SeqMem h p f) (hg : SeqMem h q g) (z : Lattice d) :
    Summable (fun m => f m*g (z-m)) ∧
    Summable (fun m => f m*reflect g (z-m)) ∧
    Summable (fun m => reflect f m*g (z-m)) ∧
    Summable (fun m => reflect f m*reflect g (z-m)) := by
  have hp : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.1)
  have hq : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha.2.1)
  have hfr := seqMem_reflect h hh p hp f hf
  have hgr := seqMem_reflect h hh q hq g hg
  exact ⟨(young_absolute_fourier h hh p q r ha f g hf hg z),
    (young_absolute_fourier h hh p q r ha f (reflect g) hf hgr z),
    (young_absolute_fourier h hh p q r ha (reflect f) g hfr hg z),
    (young_absolute_fourier h hh p q r ha (reflect f) (reflect g) hfr hgr z)⟩

theorem convF_phi_pair {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r)
    (f g : Seq d) (hf : SeqMem h p f) (hg : SeqMem h q g) (z : Lattice d) :
    convF h (phi f) (phi g) z =
      a*a*convF h f g z + a*b*convF h f (reflect g) z +
      b*a*convF h (reflect f) g z + b*b*convF h (reflect f) (reflect g) z := by
  obtain ⟨H₁,H₂,H₃,H₄⟩ := reflected_pairs_summable h hh p q r ha f g hf hg z
  exact convF_four_expand h f (reflect f) g (reflect g) a b a b z H₁ H₂ H₃ H₄

theorem convF_phi_second {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r)
    (f g : Seq d) (hf : SeqMem h p f) (hg : SeqMem h q g) (z : Lattice d) :
    convF h f (phi g) z = a*convF h f g z + b*convF h f (reflect g) z := by
  obtain ⟨H₁,H₂,H₃,H₄⟩ := reflected_pairs_summable h hh p q r ha f g hf hg z
  have E := convF_four_expand h f (reflect f) g (reflect g) 1 0 a b z H₁ H₂ H₃ H₄
  simpa [phi, mix, reflect] using E

/-- Algebraic coefficients in the transported joint product. -/
theorem joint_transport_coefficients (U V W Z : ℂ) :
    b*(a*a*U+a*b*V+b*a*W+b*b*Z) +
      a*(a*a*Z+a*b*W+b*a*V+b*b*U) = (U+V+W-Z)/2 := by
  apply Complex.ext <;>
    norm_num [a,b,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring

theorem mixed_transport_coefficients (U V W Z : ℂ) :
    b*(a*U+b*V)+a*(a*Z+b*W) = (U+W+Complex.I*Z-Complex.I*V)/2 := by
  apply Complex.ext <;>
    norm_num [a,b,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring

/-- The original joint direct series equals its transport on the full Young
exponent domain, including endpoints. No injectivity of the Fourier transform
or Plancherel assumption is needed. -/
theorem joint_transport_full {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r)
    (f g : Seq d) (hf : SeqMem h p f) (hg : SeqMem h q g) :
    convH h f g = convHTransport h f g := by
  have R (u v : Seq d) (z : Lattice d) :
      convF h u v (-z) = convF h (reflect u) (reflect v) z :=
    congrFun (convF_reflect_both h u v) z
  have rr (u : Seq d) : reflect (reflect u) = u := by
    funext z; simp [reflect]
  funext z
  rw [hartley_fourier_expansion h hh p q r ha f g hf hg]
  change _ = b*convF h (phi f) (phi g) z + a*convF h (phi f) (phi g) (-z)
  rw [convF_phi_pair h hh p q r ha f g hf hg z,
    convF_phi_pair h hh p q r ha f g hf hg (-z)]
  simp only [R, rr]
  exact (joint_transport_coefficients _ _ _ _).symm

/-- The original mixed direct series equals its transport on the same domain. -/
theorem mixed_transport_full {d : ℕ} (h : ℝ) (hh : 0 < h)
    (p q r : ℝ≥0∞) (ha : Targets.YoungAdmissible p q r)
    (f g : Seq d) (hf : SeqMem h p f) (hg : SeqMem h q g) :
    convHF h f g = convHFTransport h f g := by
  have R (u v : Seq d) (z : Lattice d) :
      convF h u v (-z) = convF h (reflect u) (reflect v) z :=
    congrFun (convF_reflect_both h u v) z
  have rr (u : Seq d) : reflect (reflect u) = u := by
    funext z; simp [reflect]
  funext z
  rw [mixed_fourier_expansion h hh p q r ha f g hf hg]
  change _ = b*convF h f (phi g) z + a*convF h f (phi g) (-z)
  rw [convF_phi_second h hh p q r ha f g hf hg z,
    convF_phi_second h hh p q r ha f g hf hg (-z)]
  simp only [R, rr]
  exact (mixed_transport_coefficients _ _ _ _).symm

theorem young_one_one_one : Targets.YoungAdmissible 1 1 1 := by
  norm_num [Targets.YoungAdmissible]

theorem convH_mem_one {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) : SeqMem h 1 (convH h f g) := by
  rw [joint_transport_full h hh 1 1 1 young_one_one_one f g hf hg]
  exact phiInv_mem_one h hh _ (convF_mem_one h hh _ _ (phi_mem_one h hh f hf) (phi_mem_one h hh g hg))

theorem convHF_mem_one {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) : SeqMem h 1 (convHF h f g) := by
  rw [mixed_transport_full h hh 1 1 1 young_one_one_one f g hf hg]
  exact phiInv_mem_one h hh _ (convF_mem_one h hh _ _ hf (phi_mem_one h hh g hg))

theorem joint_convolution_factorization {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) (y : Frequency d) :
    jointHartley h (convH h f g) y = jointHartley h f y * jointHartley h g y := by
  rw [joint_operator_weighted_l1 h hh _ (convH_mem_one h hh f g hf hg),
    joint_operator_weighted_l1 h hh f hf, joint_operator_weighted_l1 h hh g hg,
    joint_transport_full h hh 1 1 1 young_one_one_one f g hf hg, phi_convHTransport]
  exact fourier_convolution_factorization h hh _ _ (phi_mem_one h hh f hf) (phi_mem_one h hh g hg) y

theorem mixed_convolution_factorization {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) (y : Frequency d) :
    jointHartley h (convHF h f g) y = fourier h f y * jointHartley h g y := by
  rw [joint_operator_weighted_l1 h hh _ (convHF_mem_one h hh f g hf hg),
    joint_operator_weighted_l1 h hh g hg,
    mixed_transport_full h hh 1 1 1 young_one_one_one f g hf hg, phi_convHFTransport]
  exact fourier_convolution_factorization h hh _ _ hf (phi_mem_one h hh g hg) y

/-- All clauses of the existing ConvRepresentation target. The sharper general
Young bound is a separate target, not asserted here. -/
theorem convRepresentation_candidate : Targets.ConvRepresentation := by
  intro d h f g hh hf hg
  exact ⟨joint_transport_full h hh 1 1 1 young_one_one_one f g hf hg,
    mixed_transport_full h hh 1 1 1 young_one_one_one f g hf hg,
    joint_convolution_factorization h hh f g hf hg,
    mixed_convolution_factorization h hh f g hf hg,
    separable_convolution_factorization h hh f g hf hg⟩

theorem joint_eq_mixed_phi {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) :
    convH h f g = convHF h (phi f) g := by
  rw [joint_transport_full h hh 1 1 1 young_one_one_one f g hf hg,
    mixed_transport_full h hh 1 1 1 young_one_one_one (phi f) g (phi_mem_one h hh f hf) hg] <;> rfl

end Hartley
