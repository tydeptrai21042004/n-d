import Hartley.UniformTransforms
import Hartley.ReflectionTensor

open scoped BigOperators ENNReal
open MeasureTheory
namespace Hartley

/-- Reindexing by an involution, used for both coefficients and kernels. -/
def involutionEquiv {X : Type*} (r : X → X) (hr : Function.Involutive r) : X ≃ X where
  toFun := r
  invFun := r
  left_inv := hr
  right_inv := hr

theorem mix_summable_norm {X : Type*} (r : X → X) (hr : Function.Involutive r)
    (f : X → ℂ) (hf : Summable (fun x => ‖f x‖)) : Summable (fun x => ‖mix r f x‖) := by
  have hr' : Summable (fun x => ‖f (r x)‖) :=
    (involutionEquiv r hr).summable_iff.mpr hf
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    ((hf.mul_left ‖a‖).add (hr'.mul_left ‖b‖))
  intro x
  simpa only [mix, norm_mul] using norm_add_le (a * f x) (b * f (r x))

/-- Transfer one reflection mixture from the coefficient sequence to the kernel.
The pairing is bilinear, not sesquilinear. Absolute convergence justifies both sums. -/
theorem kernel_mix_transfer {X : Type*} (r : X → X) (hr : Function.Involutive r)
    (f K : X → ℂ) (hf : Summable (fun x => ‖f x‖)) (M : ℝ)
    (hK : ∀ x, ‖K x‖ ≤ M) :
    (∑' x, mix r f x * K x) = ∑' x, f x * mix r K x := by
  have hfr : Summable (fun x => ‖f (r x)‖) :=
    (involutionEquiv r hr).summable_iff.mpr hf
  have summable_pair (g L : X → ℂ) (hg : Summable (fun x => ‖g x‖))
      (hL : ∀ x, ‖L x‖ ≤ M) : Summable (fun x => g x * L x) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hg.mul_right M)
    intro x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hL x) (norm_nonneg _)
  have h1 := summable_pair f K hf hK
  have h2 := summable_pair (fun x => f (r x)) K hfr hK
  have h3 := summable_pair f (fun x => K (r x)) hf (fun x => hK (r x))
  have reindex : (∑' x, f (r x) * K x) = ∑' x, f x * K (r x) := by
    calc
      _ = ∑' x, f (r (r x)) * K (r x) :=
        ((involutionEquiv r hr).tsum_eq (fun x => f (r x) * K x)).symm
      _ = _ := by
        apply tsum_congr
        intro x
        rw [hr x]
  have L : (fun x => mix r f x * K x) =
      (fun x => a * (f x * K x) + b * (f (r x) * K x)) := by
    funext x; unfold mix; ring
  have R : (fun x => f x * mix r K x) =
      (fun x => a * (f x * K x) + b * (f x * K (r x))) := by
    funext x; unfold mix; ring
  rw [L, R, (h1.mul_left a).tsum_add (h2.mul_left b),
    (h1.mul_left a).tsum_add (h3.mul_left b)]
  simp only [tsum_mul_left, reindex]

/-- Each selected coordinate uses cas; the others retain the Fourier character. -/
noncomputable def hybridFactor {d : ℕ} (S : Finset (Fin d)) (h : ℝ)
    (n : Lattice d) (y : Frequency d) (j : Fin d) : ℂ :=
  if j ∈ S then (cas (h * (n j : ℝ) * y j) : ℂ)
  else fourierKernel (h * (n j : ℝ) * y j)

noncomputable def hybridKernel {d : ℕ} (S : Finset (Fin d)) (h : ℝ)
    (y : Frequency d) (n : Lattice d) : ℂ :=
  ∏ j, hybridFactor S h n y j

theorem fourierKernel_finset_sum {J : Type*} (s : Finset J) (v : J → ℝ) :
    fourierKernel (∑ j ∈ s, v j) = ∏ j ∈ s, fourierKernel (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fourierKernel]
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, fourierKernel_add, ih]

theorem hybrid_empty {d : ℕ} (h : ℝ) (y : Frequency d) (n : Lattice d) :
    hybridKernel ∅ h y n = fourierKernel (phase h n y) := by
  unfold hybridKernel phase
  simp only [hybridFactor, Finset.notMem_empty, if_false, Finset.mul_sum]
  rw [fourierKernel_finset_sum]
  apply Finset.prod_congr rfl
  intro j hj
  congr 1
  ring

theorem hybrid_full {d : ℕ} (h : ℝ) (y : Frequency d) (n : Lattice d) :
    hybridKernel Finset.univ h y n = ∏ j, (cas (h * (n j : ℝ) * y j) : ℂ) := by
  simp [hybridKernel, hybridFactor]

theorem hybrid_bound {d : ℕ} (S : Finset (Fin d)) (h : ℝ)
    (y : Frequency d) (n : Lattice d) : ‖hybridKernel S h y n‖ ≤ (Real.sqrt 2)^d := by
  have hs : 1 ≤ Real.sqrt 2 := by
    have hsq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  unfold hybridKernel
  rw [norm_prod]
  calc
    _ ≤ ∏ _j : Fin d, Real.sqrt 2 := by
      apply Finset.prod_le_prod
      · intro j hj; exact norm_nonneg _
      · intro j hj
        by_cases hm : j ∈ S
        · simpa [hybridFactor, hm, Complex.norm_real, Real.norm_eq_abs] using
            cas_abs_bound (h * (n j : ℝ) * y j)
        · rw [hybridFactor, if_neg hm, fourierKernel_norm]
          exact hs
    _ = _ := by simp

/-- Replacing one Fourier factor with cas via the exact complex coefficients. -/
theorem hybrid_mix_insert {d : ℕ} (S : Finset (Fin d)) (j : Fin d) (hj : j ∉ S)
    (h : ℝ) (y : Frequency d) :
    mix (flip j) (hybridKernel S h y) = hybridKernel (insert j S) h y := by
  classical
  funext n
  let U := (Finset.univ : Finset (Fin d)).erase j
  let P := ∏ k ∈ U, hybridFactor S h n y k
  let t := h * (n j : ℝ) * y j
  have E₁ : hybridKernel S h y n = P * fourierKernel t := by
    unfold hybridKernel
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    simp [P, U, t, hybridFactor, hj]
  have E₂ : hybridKernel S h y (flip j n) = P * fourierKernel (-t) := by
    unfold hybridKernel
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    have H : (∏ k ∈ U, hybridFactor S h (flip j n) y k) = P := by
      apply Finset.prod_congr rfl
      intro k hk
      have hk' : k ≠ j := (Finset.mem_erase.mp hk).1
      simp [hybridFactor, flip, hk']
    change (∏ k ∈ U, _) * _ = _
    rw [H]
    have Hflip : flip j n j = -n j := by simp [flip]
    have Et : h * (-(n j : ℝ)) * y j = -t := by dsimp [t]; ring
    rw [hybridFactor, if_neg hj, Hflip, Int.cast_neg, Et]
  have E₃ : hybridKernel (insert j S) h y n = P * (cas t : ℂ) := by
    unfold hybridKernel
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    have H : (∏ k ∈ U, hybridFactor (insert j S) h n y k) = P := by
      apply Finset.prod_congr rfl
      intro k hk
      have hk' : k ≠ j := (Finset.mem_erase.mp hk).1
      simp [hybridFactor, hk']
    change (∏ k ∈ U, _) * _ = _
    rw [H]
    simp [hybridFactor, t]
  rw [mix, E₁, E₂, E₃, cas_fourier_kernel]
  ring

/-- Induction along the actual list of coordinate reflections in tensorPhi. -/
theorem tensor_series_hybrid {d : ℕ} (l : List (Fin d)) (hl : l.Nodup)
    (h : ℝ) (y : Frequency d) (f : Seq d) (hf : Summable (fun n => ‖f n‖)) :
    (∑' n, (l.foldl (fun g j => mix (flip j) g) f) n * hybridKernel ∅ h y n) =
      ∑' n, f n * hybridKernel l.toFinset h y n := by
  induction l generalizing f with
  | nil => simp
  | cons j l ih =>
    have hj : j ∉ l := (List.nodup_cons.mp hl).1
    have ht : l.Nodup := (List.nodup_cons.mp hl).2
    have hm := mix_summable_norm (flip j) (flip_involutive j) f hf
    rw [List.foldl_cons, ih ht (mix (flip j) f) hm]
    rw [kernel_mix_transfer (flip j) (flip_involutive j) f (hybridKernel l.toFinset h y)
      hf ((Real.sqrt 2)^d) (hybrid_bound l.toFinset h y)]
    rw [hybrid_mix_insert l.toFinset j (by simpa using hj) h y]
    simp

theorem sep_operator_l1 {d : ℕ} (h : ℝ) (f : Seq d)
    (hf : Summable (fun n => ‖f n‖)) : sepHartley h f = fourier h (tensorPhi f) := by
  funext y
  let l := List.ofFn (fun j : Fin d => j)
  have hl : l.Nodup := by
    change (List.ofFn (fun j : Fin d => j)).Pairwise (fun i j => i ≠ j)
    rw [List.pairwise_ofFn]
    intro i j hij
    exact ne_of_lt hij
  have hu : l.toFinset = Finset.univ := by
    ext j; simp [l]
  have H := tensor_series_hybrid l hl h y f hf
  rw [hu] at H
  simp_rw [hybrid_empty, hybrid_full] at H
  unfold sepHartley fourier tensorPhi
  rw [← H]

theorem operatorRepresentation_candidate : Targets.OperatorRepresentation := by
  intro d h f hh hf
  exact ⟨joint_operator_weighted_l1 h hh f hf,
    sep_operator_l1 h f (seqMem_one_summable h hh f hf)⟩

end Hartley
