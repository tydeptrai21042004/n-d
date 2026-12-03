import Hartley.Applications

open scoped BigOperators
namespace Hartley

/-- Symmetry of the actual finite periodic Hartley matrices. These are
necessary for the inverse and duality arguments but are not orthogonality. -/
theorem finiteJoint_symmetric_candidate {m d : ℕ} [NeZero m] (n k : Grid m d) :
    finiteJointKernel n k = finiteJointKernel k n := by
  unfold finiteJointKernel
  have H : (∑ j : Fin d, ((n j).val : ℝ)*((k j).val : ℝ)) =
      ∑ j : Fin d, ((k j).val : ℝ)*((n j).val : ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact mul_comm _ _
  rw [H]

theorem finiteSep_symmetric_candidate {m d : ℕ} [NeZero m] (n k : Grid m d) :
    finiteSepKernel n k = finiteSepKernel k n := by
  unfold finiteSepKernel
  apply Finset.prod_congr rfl
  intro j hj
  congr 1
  ring

/-- Four-point real midpoint functional in eq:comp-midpoint. -/
noncomputable def midpointFunctional (x : Fin 4 → ℝ) : ℝ :=
  (1-Real.sqrt 2)/4*(x 0+x 3)+(1+Real.sqrt 2)/4*(x 1+x 2)

theorem midpointFunctional_bound_candidate (x : Fin 4 → ℝ)
    (hx : ∀ j, |x j| ≤ 1) : |midpointFunctional x| ≤ Real.sqrt 2 := by
  have hs : 1 ≤ Real.sqrt 2 := by
    have H := Real.sqrt_le_sqrt (by norm_num : (1:ℝ) ≤ 2)
    simpa using H
  have A : |(1-Real.sqrt 2)/4| = (Real.sqrt 2-1)/4 := by
    rw [abs_of_nonpos (by linarith)]; ring
  have B : |(1+Real.sqrt 2)/4| = (1+Real.sqrt 2)/4 := abs_of_nonneg (by positivity)
  have C : |x 0+x 3| ≤ 2 := (abs_add_le _ _).trans (by linarith [hx 0,hx 3])
  have D : |x 1+x 2| ≤ 2 := (abs_add_le _ _).trans (by linarith [hx 1,hx 2])
  unfold midpointFunctional
  calc
    _ ≤ |(1-Real.sqrt 2)/4*(x 0+x 3)|+|(1+Real.sqrt 2)/4*(x 1+x 2)| := abs_add_le _ _
    _ = (Real.sqrt 2-1)/4*|x 0+x 3|+(1+Real.sqrt 2)/4*|x 1+x 2| := by rw [abs_mul,abs_mul,A,B]
    _ ≤ (Real.sqrt 2-1)/4*2+(1+Real.sqrt 2)/4*2 :=
      add_le_add (mul_le_mul_of_nonneg_left C (by linarith)) (mul_le_mul_of_nonneg_left D (by positivity))
    _ = _ := by ring

theorem midpointFunctional_attains_candidate :
    ∃ x : Fin 4 → ℝ, (∀ j, |x j| ≤ 1) ∧ midpointFunctional x = Real.sqrt 2 := by
  let x : Fin 4 → ℝ := fun j => if j=0 ∨ j=3 then -1 else 1
  refine ⟨x,fun j => ?_,?_⟩
  · simp only [x]; split_ifs <;> norm_num
  · norm_num [midpointFunctional,x] <;> ring

end Hartley
