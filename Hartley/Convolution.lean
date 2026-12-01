import Hartley.Lattice

open scoped BigOperators
namespace Hartley

noncomputable def convF {d : ℕ} (h : ℝ) (f g : Seq d) (n : Lattice d) : ℂ :=
  (h : ℂ)^d * ∑' m, f m * g (n - m)

noncomputable def convH {d : ℕ} (h : ℝ) (f g : Seq d) (n : Lattice d) : ℂ :=
  (h : ℂ)^d / 2 * ∑' m, f m * (g (n-m) + g (m-n) + g (n+m) - g (-n-m))

noncomputable def convHF {d : ℕ} (h : ℝ) (f g : Seq d) (n : Lattice d) : ℂ :=
  (h : ℂ)^d / 2 * ∑' m, f m * (g (n-m) + g (n+m) + Complex.I*g (-n-m) - Complex.I*g (m-n))

noncomputable def convSep {d : ℕ} (h : ℝ) (f g : Seq d) : Seq d :=
  tensorPhiInv (convF h (tensorPhi f) (tensorPhi g))

/-- Transported form, not yet proved equal to the direct series on ℓ¹. -/
noncomputable def convHTransport {d : ℕ} (h : ℝ) (f g : Seq d) : Seq d :=
  phiInv (convF h (phi f) (phi g))

noncomputable def convHFTransport {d : ℕ} (h : ℝ) (f g : Seq d) : Seq d :=
  phiInv (convF h f (phi g))

theorem phi_convHTransport {d : ℕ} (h : ℝ) (f g : Seq d) :
    phi (convHTransport h f g) = convF h (phi f) (phi g) := phi_inverse' _

theorem phi_convHFTransport {d : ℕ} (h : ℝ) (f g : Seq d) :
    phi (convHFTransport h f g) = convF h f (phi g) := phi_inverse' _

/-- Direct kernels agree pointwise for an even first factor after reindexing;
    this algebraic identity treats the four terms, prior to series reindexing. -/
theorem even_H_four_terms (x y : ℂ) : (x + y + x - y) / 2 = x := by ring

theorem even_HF_four_terms (x y : ℂ) : (x + x + Complex.I*y - Complex.I*y) / 2 = x := by ring

end Hartley
