import Hartley.Convolution
import Hartley.Reconstruction

open scoped BigOperators ENNReal
open MeasureTheory
namespace Hartley

def basisVec {d : ℕ} (j : Fin d) : Lattice d := fun k => if k = j then 1 else 0

noncomputable def laplacian {d : ℕ} (h : ℝ) (f : Seq d) (n : Lattice d) : ℂ :=
  (h : ℂ)⁻¹ ^ 2 * ∑ j, (f (n+basisVec j) + f (n-basisVec j) - 2*f n)

noncomputable def omega {d : ℕ} (h : ℝ) (y : Frequency d) : ℝ :=
  (4/h^2) * ∑ j, Real.sin (h * y j / 2)^2

theorem omega_nonnegative {d : ℕ} (h : ℝ) (y : Frequency d) : 0 ≤ omega h y := by
  unfold omega
  exact mul_nonneg (div_nonneg (by norm_num) (sq_nonneg h)) (Finset.sum_nonneg (fun j _ => sq_nonneg _))

theorem omega_upper {d : ℕ} (h : ℝ) (y : Frequency d) : omega h y ≤ 4 * (d : ℝ) / h^2 := by
  have hs : (∑ j : Fin d, Real.sin (h * y j / 2)^2) ≤ (d : ℝ) := by
    calc
      _ ≤ ∑ _j : Fin d, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have h₁ := Real.sin_le_one (h * y j / 2)
        have h₂ := Real.neg_one_le_sin (h * y j / 2)
        nlinarith [mul_nonneg (sub_nonneg.mpr h₁) ((show 0 ≤ Real.sin (h * y j / 2) + 1 by linarith))]
      _ = _ := by simp
  unfold omega
  calc
    _ ≤ (4/h^2) * (d : ℝ) := mul_le_mul_of_nonneg_left hs (div_nonneg (by norm_num) (sq_nonneg h))
    _ = _ := by ring

noncomputable def besselI (k : ℤ) (s : ℝ) : ℝ :=
  ∑' m : ℕ, (s/2)^(2*m+k.natAbs) / ((Nat.factorial m : ℝ) * (Nat.factorial (m+k.natAbs) : ℝ))

/-- Nonnegative-order Bessel J; the negative even orders in the paper agree. -/
noncomputable def besselJEven (n : ℤ) (s : ℝ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ)^m * (s/2)^(2*m+2*n.natAbs) /
    ((Nat.factorial m : ℝ) * (Nat.factorial (m+2*n.natAbs) : ℝ))

noncomputable def heatSymbol {d : ℕ} (h t : ℝ) (y : Frequency d) : ℂ :=
  (Real.exp (-t*omega h y) : ℂ)

noncomputable def heatKernel {d : ℕ} (h t : ℝ) : Seq d :=
  if t = 0 then delta h 0 else inverseFourier h (heatSymbol h t)

noncomputable def heatBessel {d : ℕ} (h t : ℝ) (n : Lattice d) : ℂ :=
  (((h^d)⁻¹ * (∏ j, Real.exp (-(2*t/h^2)) * besselI (n j) (2*t/h^2))) : ℝ)

noncomputable def waveCosSymbol {d : ℕ} (h c t : ℝ) (y : Frequency d) : ℂ :=
  (Real.cos (c*t*Real.sqrt (omega h y)) : ℂ)

noncomputable def waveSinSymbol {d : ℕ} (h c t : ℝ) (y : Frequency d) : ℂ :=
  if omega h y = 0 then (t : ℂ) else
    (Real.sin (c*t*Real.sqrt (omega h y)) / (c*Real.sqrt (omega h y)) : ℝ)

noncomputable def waveCosKernel {d : ℕ} (h c t : ℝ) : Seq d := inverseFourier h (waveCosSymbol h c t)
noncomputable def waveSinKernel {d : ℕ} (h c t : ℝ) : Seq d := inverseFourier h (waveSinSymbol h c t)

noncomputable def heatSolution {d : ℕ} (h κ : ℝ) (f : Seq d) (t : ℝ) : Seq d :=
  convF h (heatKernel h (κ*t)) f
noncomputable def waveSolution {d : ℕ} (h c : ℝ) (f g : Seq d) (t : ℝ) : Seq d :=
  convF h (waveCosKernel h c t) f + convF h (waveSinKernel h c t) g

abbrev Grid (m d : ℕ) := Fin d → ZMod m

noncomputable def finiteJointKernel {m d : ℕ} [NeZero m] (n k : Grid m d) : ℝ :=
  cas (2 * Real.pi / (m : ℝ) * ∑ j, ((n j).val : ℝ) * ((k j).val : ℝ))
noncomputable def finiteSepKernel {m d : ℕ} [NeZero m] (n k : Grid m d) : ℝ :=
  ∏ j, cas (2 * Real.pi / (m : ℝ) * ((n j).val : ℝ) * ((k j).val : ℝ))

noncomputable def finiteTransform {X : Type*} [Fintype X] (A : X → X → ℝ) (f : X → ℂ) (k : X) : ℂ :=
  ∑ n, f n * (A n k : ℂ)
noncomputable def finiteInverse {X : Type*} [Fintype X] (A : X → X → ℝ) (e : X → ℂ) (n : X) : ℂ :=
  (Fintype.card X : ℂ)⁻¹ * ∑ k, e k * (A n k : ℂ)

end Hartley
