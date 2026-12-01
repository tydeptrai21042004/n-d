import Hartley.Lattice

namespace Hartley

/-- Inverses for a list of bijections are applied in reverse order. -/
theorem fold_reverse_cancel {J X : Type*} (F G : J → X → X)
    (h : ∀ j x, G j (F j x) = x) (l : List J) (x : X) :
    l.reverse.foldl (fun y j => G j y) (l.foldl (fun y j => F j y) x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih (F j x), h]

theorem tensor_inverse {d : ℕ} (f : Seq d) : tensorPhiInv (tensorPhi f) = f := by
  unfold tensorPhiInv tensorPhi
  exact fold_reverse_cancel (fun j => mix (flip j)) (fun j => unmix (flip j))
    (fun j g => unmix_mix (flip j) (flip_involutive j) g) _ f

theorem tensor_inverse' {d : ℕ} (f : Seq d) : tensorPhi (tensorPhiInv f) = f := by
  unfold tensorPhiInv tensorPhi
  let l := List.ofFn (fun j : Fin d => j)
  have H := fold_reverse_cancel (fun j : Fin d => unmix (flip j))
    (fun j => mix (flip j)) (fun j g => mix_unmix (flip j) (flip_involutive j) g) l.reverse f
  simpa only [List.reverse_reverse, l] using H

noncomputable def tensorPhiEquiv (d : ℕ) : Seq d ≃ Seq d where
  toFun := tensorPhi
  invFun := tensorPhiInv
  left_inv := tensor_inverse
  right_inv := tensor_inverse'

theorem mix_commuting {X : Type*} (r s : X → X) (h : ∀ x, r (s x) = s (r x))
    (f : X → ℂ) : mix r (mix s f) = mix s (mix r f) := by
  funext x
  simp only [mix, h x]
  ring

theorem coordinate_mix_comm {d : ℕ} (j k : Fin d) (f : Seq d) :
    mix (flip j) (mix (flip k) f) = mix (flip k) (mix (flip j) f) :=
  mix_commuting _ _ (flip_comm j k) f

theorem phi_even_iff {d : ℕ} (f : Seq d) : phi f = f ↔ reflect f = f := by
  constructor
  · intro hf
    funext n
    have hn := congrFun hf n
    change a * f n + b * f (-n) = f n at hn
    change f (-n) = f n
    have hb : b ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      norm_num [b] at this
    apply mul_left_cancel₀ hb
    calc
      b * f (-n) = f n - a * f n := by linear_combination hn
      _ = b * f n := by linear_combination (-f n) * coeff_sum
  · intro hf
    exact mix_even Neg.neg f (fun n => congrFun hf n)

/-- The inverse's fixed points are exactly the even functions. -/
theorem phiInv_even_iff {d : ℕ} (f : Seq d) : phiInv f = f ↔ reflect f = f := by
  rw [← phi_even_iff]
  constructor
  · intro h
    have H := phi_inverse' f
    rw [h] at H
    exact H
  · intro h
    have H := phi_inverse f
    rw [h] at H
    exact H

end Hartley
