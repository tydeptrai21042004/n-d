import Hartley.FiniteInterpolation

open scoped BigOperators
namespace Hartley

noncomputable def matrixApply {I J : Type*} [Fintype I]
    (K : I → J → ℂ) (x : I → ℂ) (j : J) : ℂ := ∑ i, K i j*x i

/-- The matrix form is the genuine dual pairing, with weights on the range. -/
theorem matrix_pair_candidate {I J : Type*} [Fintype I] [Fintype J]
    (K : I → J → ℂ) (w : J → ℝ) (x : I → ℂ) (y : J → ℂ) :
    bilinearForm (fun i j => (w j : ℂ)*K i j) x y =
      ∑ j, (w j : ℂ)*matrixApply K x j*y j := by
  unfold bilinearForm matrixApply
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem matrix_endpoint_one_candidate {I J : Type*} [Fintype I] [Fintype J]
    (K : I → J → ℂ) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (M : ℝ) (_hM : 0 ≤ M)
    (hK : ∀ i j, ‖K i j‖ ≤ M) (x : I → ℂ) (y : J → ℂ)
    (hx : weightedPower (fun _ : I => 1) 1 x = 1) (hy : weightedPower w 1 y = 1) :
    ‖bilinearForm (fun i j => (w j : ℂ)*K i j) x y‖ ≤ M := by
  have hX : (∑ i, ‖x i‖)=1 := by simpa [weightedPower] using hx
  have hY : (∑ j, w j*‖y j‖)=1 := by simpa [weightedPower] using hy
  have h (j : J) : ‖matrixApply K x j‖ ≤ M := by
    unfold matrixApply
    calc
      _ ≤ ∑ i, ‖K i j*x i‖ := norm_sum_le _ _
      _ ≤ ∑ i, M*‖x i‖ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hK i j) (norm_nonneg _)
      _ = M := by rw [← Finset.mul_sum,hX,mul_one]
  rw [matrix_pair_candidate]
  calc
    _ ≤ ∑ j, ‖(w j:ℂ)*matrixApply K x j*y j‖ := norm_sum_le _ _
    _ ≤ ∑ j, M*(w j*‖y j‖) := by
      apply Finset.sum_le_sum
      intro j hj
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw j)]
      calc
        _ ≤ w j*M*‖y j‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h j) (hw j)) (norm_nonneg _)
        _ = _ := by ring
    _ = M := by rw [← Finset.mul_sum,hY,mul_one]

/-- Normalized L² endpoint from a contraction of the squared moment.
The estimate 2ab≤a²+b² avoids a second interpolation theorem. -/
theorem matrix_endpoint_two_candidate {I J : Type*} [Fintype I] [Fintype J]
    (K : I → J → ℂ) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hK : ∀ x : I → ℂ, weightedPower w 2 (matrixApply K x) ≤ weightedPower (fun _ => 1) 2 x)
    (x : I → ℂ) (y : J → ℂ)
    (hx : weightedPower (fun _ : I => 1) 2 x = 1) (hy : weightedPower w 2 y = 1) :
    ‖bilinearForm (fun i j => (w j : ℂ)*K i j) x y‖ ≤ 1 := by
  rw [matrix_pair_candidate]
  have H := (hK x).trans hx.le
  simp only [weightedPower,Real.rpow_two] at H hy
  calc
    _ ≤ ∑ j, ‖(w j:ℂ)*matrixApply K x j*y j‖ := norm_sum_le _ _
    _ ≤ ∑ j, w j*(‖matrixApply K x j‖^2+‖y j‖^2)/2 := by
      apply Finset.sum_le_sum
      intro j hj
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw j)]
      nlinarith [mul_nonneg (hw j) (sq_nonneg (‖matrixApply K x j‖-‖y j‖))]
    _ = ((∑ j, w j*‖matrixApply K x j‖^2)+(∑ j, w j*‖y j‖^2))/2 := by
      simp_rw [mul_add,add_div]
      rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    _ ≤ 1 := by linarith

/-- Explicit complex norming vector for a q-moment. No abstract duality
or existence of an extremizer of an operator is assumed. -/
noncomputable def normingVector (q R : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else (starRingEnd ℂ) z / (‖z‖:ℂ) * (((‖z‖/R)^(q-1) : ℝ):ℂ)

theorem normingVector_norm_candidate (q R : ℝ) (hq : 1 < q) (hR : 0 < R) (z : ℂ) :
    ‖normingVector q R z‖ = (‖z‖/R)^(q-1) := by
  by_cases hz : z=0
  · simp [normingVector,hz,Real.zero_rpow (by linarith : q-1 ≠ 0)]
  · have h := norm_pos_iff.mpr hz
    rw [normingVector,if_neg hz,norm_mul,norm_div,Complex.norm_conj,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos h,div_self h.ne',one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (div_nonneg h.le hR.le) _)]

theorem normingVector_pair_candidate (q R : ℝ) (hq : 1 < q) (hR : 0 < R) (z : ℂ) :
    z * normingVector q R z = ((‖z‖^q / R^(q-1) : ℝ):ℂ) := by
  by_cases hz : z=0
  · simp [normingVector,hz,Real.zero_rpow (by linarith : q ≠ 0)]
  · have h := norm_pos_iff.mpr hz
    rw [normingVector,if_neg hz,show z*((starRingEnd ℂ) z/(‖z‖:ℂ)*(((‖z‖/R)^(q-1):ℝ):ℂ)) =
      (z*(starRingEnd ℂ) z)/(‖z‖:ℂ)*(((‖z‖/R)^(q-1):ℝ):ℂ) by ring,
      Complex.mul_conj,← Complex.sq_norm]
    push_cast
    rw [Real.div_rpow h.le hR.le]
    have E : ‖z‖ * ‖z‖^(q-1) = ‖z‖^q := by
      calc
        ‖z‖ * ‖z‖^(q-1) = ‖z‖^(1 : ℝ) * ‖z‖^(q-1) := by rw [Real.rpow_one]
        _ = ‖z‖^q := by rw [← Real.rpow_add h, show (1 : ℝ)+(q-1)=q by ring]
    norm_cast
    calc
      _ = ‖z‖ * ‖z‖^(q-1)/R^(q-1) := by field_simp [h.ne']
      _ = _ := by rw [E]

/-- Normalized q bound by testing against the explicit norming vector. -/
theorem matrix_normalized_HY_candidate {I J : Type*} [Fintype I] [Fintype J]
    (K : I → J → ℂ) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (M : ℝ) (hM : 0 ≤ M)
    (hK : ∀ i j, ‖K i j‖ ≤ M)
    (hL2 : ∀ x : I → ℂ, weightedPower w 2 (matrixApply K x) ≤ weightedPower (fun _ => 1) 2 x)
    (p q θ : ℝ) (hp : 1 < p) (hq : 1 < q) (hqp : (q-1)*p=q)
    (hθ : θ ∈ Set.Icc (0:ℝ) 1) (hcenter : p*(1-θ/2)=1)
    (x : I → ℂ) (hx : weightedPower (fun _ : I => 1) p x = 1) :
    (weightedPower w q (matrixApply K x))^(1/q) ≤ M^(1-θ) := by
  let Z := matrixApply K x
  let S := weightedPower w q Z
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (Real.rpow_nonneg (norm_nonneg _) _))
  let R := S^(1/q)
  by_cases hs : S=0
  · change R ≤ _
    simp only [R,hs,Real.zero_rpow (by positivity : 1/q ≠ 0)]
    exact Real.rpow_nonneg hM _
  have hR : 0 < R := Real.rpow_pos_of_pos (lt_of_le_of_ne hS (Ne.symm hs)) _
  have hRq : R^q=S := by
    unfold R
    rw [← Real.rpow_mul hS,one_div,mul_comm, mul_inv_cancel₀ (by linarith : q ≠ 0),Real.rpow_one]
  let y := fun j => normingVector q R (Z j)
  have hy : weightedPower w p y=1 := by
    unfold weightedPower y
    have E (j : J) : w j * ‖normingVector q R (Z j)‖ ^ p =
        (w j * ‖Z j‖ ^ q) / R ^ q := by
      rw [normingVector_norm_candidate q R hq hR,
        ← Real.rpow_mul (div_nonneg (norm_nonneg (Z j)) hR.le), hqp,
        Real.div_rpow (norm_nonneg (Z j)) hR.le, mul_div_assoc]
    simp only [E]
    rw [← Finset.sum_div]
    change S/R^q=1
    rw [hRq,div_self hs]
  have H := finite_bilinear_interpolation_candidate (fun i j => (w j:ℂ)*K i j) (fun _ => 1) w p θ M 1
    (by linarith) hθ hcenter (matrix_endpoint_one_candidate K w hw M hM hK)
    (matrix_endpoint_two_candidate K w hw hL2) x y hx hy
  rw [matrix_pair_candidate] at H
  have E : (∑ j, (w j:ℂ)*matrixApply K x j*y j) = (R:ℂ) := by
    change (∑ j, (w j:ℂ)*Z j*normingVector q R (Z j)) = _
    have P (j : J) : (w j : ℂ) * Z j * normingVector q R (Z j) =
        (((w j * ‖Z j‖ ^ q) / R ^ (q-1) : ℝ) : ℂ) := by
      rw [mul_assoc, normingVector_pair_candidate q R hq hR,
        ← Complex.ofReal_mul, mul_div_assoc]
    simp only [P]
    rw [← Complex.ofReal_sum, ← Finset.sum_div]
    change ((S/R^(q-1):ℝ):ℂ) = _
    congr 1
    rw [← hRq]
    have J : R^q = R^(q-1)*R := by
      calc
        R^q = R^((q-1)+(1 : ℝ)) := by rw [show q-1+1=q by ring]
        _ = R^(q-1)*R^(1 : ℝ) := Real.rpow_add hR _ _
        _ = R^(q-1)*R := by rw [Real.rpow_one]
    rw [J]
    field_simp [(Real.rpow_pos_of_pos hR (q-1)).ne']
  rw [E,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,Real.one_rpow,mul_one] at H
  exact H

end Hartley
