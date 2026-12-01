import Hartley.YoungScaling

open scoped BigOperators ENNReal
namespace Hartley

/-- Absolute convergence of the convolution series when one input is
absolutely summable and the second has a uniform bound. -/
theorem convolution_absolute_l1_bounded {d : ℕ} (f g : Seq d)
    (hf : Summable (fun m => ‖f m‖)) (M : ℝ) (hM : ∀ m, ‖g m‖ ≤ M)
    (s : Lattice d → Lattice d) : Summable (fun m => f m * g (s m)) := by
  apply Summable.of_norm
  refine (hf.mul_right M).of_nonneg_of_le (fun m => norm_nonneg _) ?_
  intro m
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

/-- Reflection reindexing for the direct convolution terms, independent of
any interpolation or sharp Young theorem. -/
theorem even_sum_reflect {d : ℕ} (f : Seq d) (hf : reflect f = f)
    (G : Lattice d → ℂ) : (∑' m, f m * G (-m)) = ∑' m, f m * G m := by
  let e : Lattice d ≃ Lattice d := Equiv.neg _
  calc
    _ = ∑' m, f (e m) * G (-(e m)) :=
      (e.tsum_eq (fun m => f m * G (-m))).symm
    _ = _ := by
      apply tsum_congr
      intro m
      change f (-m) * G (-(-m)) = f m * G m
      rw [neg_neg]
      have he : f (-m) = f m := congrFun hf m
      rw [he]

/-- Exact even-kernel cancellation in the original series for H and HF.
The four summability hypotheses refer to concrete summands; they are supplied
by `convolution_absolute_l1_bounded` for a bounded second input. -/
theorem even_convolution_summable {d : ℕ} (h : ℝ) (f g : Seq d)
    (hf : reflect f = f) (n : Lattice d)
    (h1 : Summable (fun m => f m * g (n-m)))
    (h2 : Summable (fun m => f m * g (m-n)))
    (h3 : Summable (fun m => f m * g (n+m)))
    (h4 : Summable (fun m => f m * g (-n-m))) :
    convH h f g n = convF h f g n ∧ convHF h f g n = convF h f g n := by
  have E3 : (∑' m, f m * g (n+m)) = ∑' m, f m * g (n-m) := by
    simpa only [sub_neg_eq_add] using even_sum_reflect f hf (fun m => g (n-m))
  have E4 : (∑' m, f m * g (-n-m)) = ∑' m, f m * g (m-n) := by
    have H := even_sum_reflect f hf (fun m => g (m-n))
    have hs : (fun m : Lattice d => f m * g (-m-n)) = (fun m => f m * g (-n-m)) := by
      funext m
      have E : -m-n = -n-m := by abel
      rw [E]
    change (∑' m, f m * g (-m-n)) = _ at H
    rw [hs] at H
    exact H
  constructor
  · unfold convH convF
    have H : (fun m => f m * (g (n-m) + g (m-n) + g (n+m) - g (-n-m))) =
        (fun m => f m * g (n-m) + f m * g (m-n) + f m * g (n+m) - f m * g (-n-m)) := by
      funext m; ring
    rw [H, ((h1.add h2).add h3).tsum_sub h4, (h1.add h2).tsum_add h3,
      h1.tsum_add h2, E3, E4]
    ring
  · unfold convHF convF
    have H : (fun m => f m * (g (n-m) + g (n+m) + Complex.I*g (-n-m) - Complex.I*g (m-n))) =
        (fun m => f m * g (n-m) + f m * g (n+m) + Complex.I * (f m * g (-n-m)) - Complex.I * (f m * g (m-n))) := by
      funext m; ring
    rw [H, ((h1.add h3).add (h4.mul_left Complex.I)).tsum_sub (h2.mul_left Complex.I),
      (h1.add h3).tsum_add (h4.mul_left Complex.I), h1.tsum_add h3,
      tsum_mul_left, tsum_mul_left, E3, E4]
    ring

/-- Even-kernel lemma on the full absolutely summable × uniformly bounded
sequence domain (not restricted to finite supports). -/
theorem even_convolution_l1_bounded {d : ℕ} (h : ℝ) (f g : Seq d)
    (hf : reflect f = f) (hs : Summable (fun m => ‖f m‖))
    (M : ℝ) (hM : ∀ m, ‖g m‖ ≤ M) :
    convH h f g = convF h f g ∧ convHF h f g = convF h f g := by
  have H (n : Lattice d) := even_convolution_summable h f g hf n
    (convolution_absolute_l1_bounded f g hs M hM (fun m => n-m))
    (convolution_absolute_l1_bounded f g hs M hM (fun m => m-n))
    (convolution_absolute_l1_bounded f g hs M hM (fun m => n+m))
    (convolution_absolute_l1_bounded f g hs M hM (fun m => -n-m))
  exact ⟨funext (fun n => (H n).1), funext (fun n => (H n).2)⟩

end Hartley
