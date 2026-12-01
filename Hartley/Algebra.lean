import Mathlib

namespace Hartley

/-- Hartley's real kernel. -/
noncomputable def cas (x : ℝ) : ℝ := Real.cos x + Real.sin x

noncomputable def a : ℂ := ⟨1 / 2, 1 / 2⟩
noncomputable def b : ℂ := ⟨1 / 2, - (1 / 2)⟩

theorem coeff_sum : a + b = 1 := by
  apply Complex.ext <;> norm_num [a, b]

theorem coeff_sq_sum : a * a + b * b = 0 := by
  apply Complex.ext <;> norm_num [a, b, Complex.mul_re, Complex.mul_im]

theorem coeff_twice_prod : 2 * a * b = 1 := by
  apply Complex.ext <;> norm_num [a, b, Complex.mul_re, Complex.mul_im]

theorem coeff_prod : a * b = (1 / 2 : ℂ) := by
  linear_combination (1 / 2 : ℂ) * coeff_twice_prod

noncomputable def mix {X : Type*} (r : X → X) (f : X → ℂ) (x : X) : ℂ :=
  a * f x + b * f (r x)

noncomputable def unmix {X : Type*} (r : X → X) (f : X → ℂ) (x : X) : ℂ :=
  b * f x + a * f (r x)

theorem unmix_mix {X : Type*} (r : X → X) (hr : Function.Involutive r)
    (f : X → ℂ) : unmix r (mix r f) = f := by
  funext x
  simp only [unmix, mix, hr x]
  calc
    _ = (2 * a * b) * f x + (a * a + b * b) * f (r x) := by ring
    _ = f x := by rw [coeff_twice_prod, coeff_sq_sum]; ring

theorem mix_unmix {X : Type*} (r : X → X) (hr : Function.Involutive r)
    (f : X → ℂ) : mix r (unmix r f) = f := by
  funext x
  simp only [unmix, mix, hr x]
  calc
    _ = (2 * a * b) * f x + (a * a + b * b) * f (r x) := by ring
    _ = f x := by rw [coeff_twice_prod, coeff_sq_sum]; ring

theorem unmix_squared {X : Type*} (r : X → X) (hr : Function.Involutive r)
    (f : X → ℂ) : unmix r (unmix r f) = f ∘ r := by
  funext x
  simp only [unmix, Function.comp_apply, hr x]
  calc
    _ = (a * a + b * b) * f x + (2 * a * b) * f (r x) := by ring
    _ = f (r x) := by rw [coeff_twice_prod, coeff_sq_sum]; ring

theorem mix_even {X : Type*} (r : X → X) (f : X → ℂ)
    (hf : ∀ x, f (r x) = f x) : mix r f = f := by
  funext x
  rw [mix, hf x, ← add_mul, coeff_sum, one_mul]

/-- Pointwise form of the Bracewell product and its defect. -/
noncomputable def bracewell (A A' B B' : ℂ) : ℂ :=
  (A * B + A * B' + A' * B - A' * B') / 2

theorem bracewell_defect (A A' B B' : ℂ) :
    bracewell A A' B B' - A * B = -2 * ((A - A') / 2) * ((B - B') / 2) := by
  unfold bracewell
  ring

theorem bracewell_conversion (A A' B B' : ℂ) :
    a * (b*A+a*A') * (b*B+a*B') + b * (a*A+b*A') * (a*B+b*B') =
      bracewell A A' B B' := by
  apply Complex.ext <;>
    norm_num [a, b, bracewell, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im] <;> ring

/-- Algebraic transport; later instantiate with the convolution algebra. -/
def transport {X Y : Type*} (e : X ≃ Y) (op : Y → Y → Y) (x y : X) : X :=
  e.symm (op (e x) (e y))

theorem transport_apply {X Y : Type*} (e : X ≃ Y) (op : Y → Y → Y) (x y : X) :
    e (transport e op x y) = op (e x) (e y) := by simp [transport]

theorem transport_assoc {X Y : Type*} (e : X ≃ Y) (op : Y → Y → Y)
    (h : ∀ x y z, op (op x y) z = op x (op y z)) (x y z : X) :
    transport e op (transport e op x y) z = transport e op x (transport e op y z) := by
  apply e.injective
  simp only [transport_apply]
  exact h _ _ _

theorem transport_comm {X Y : Type*} (e : X ≃ Y) (op : Y → Y → Y)
    (h : ∀ x y, op x y = op y x) (x y : X) :
    transport e op x y = transport e op y x := by
  apply e.injective
  simp only [transport_apply]
  exact h _ _

theorem transport_left_unit {X Y : Type*} (e : X ≃ Y) (op : Y → Y → Y)
    (u : Y) (hu : ∀ y, op u y = y) (x : X) : transport e op (e.symm u) x = x := by
  apply e.injective
  simp [transport, hu]

theorem transport_right_unit {X Y : Type*} (e : X ≃ Y) (op : Y → Y → Y)
    (u : Y) (hu : ∀ y, op y u = y) (x : X) : transport e op x (e.symm u) = x := by
  apply e.injective
  simp [transport, hu]

def mixedTransport {X Y : Type*} (e : X ≃ Y) (op : Y → Y → Y) (y : Y) (x : X) : X :=
  e.symm (op y (e x))

theorem mixedTransport_assoc {X Y : Type*} (e : X ≃ Y) (op : Y → Y → Y)
    (h : ∀ x y z, op (op x y) z = op x (op y z)) (y z : Y) (x : X) :
    mixedTransport e op (op y z) x = mixedTransport e op y (mixedTransport e op z x) := by
  apply e.injective
  simpa [mixedTransport] using h y z (e x)

end Hartley
