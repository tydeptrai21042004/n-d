import Hartley.Extensions.AlgebraTransportV75

open MeasureTheory
open scoped ENNReal BigOperators
namespace Hartley

noncomputable def hartleyExampleV75 {d : ℕ} (h t : ℝ) (j : Fin d) : Seq d :=
  delta h 0 + (t:ℂ) • delta h (basisVec j)

theorem hartleyExample_mem_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (t : ℝ) (j : Fin d) :
    SeqMem h 1 (hartleyExampleV75 h t j) := by
  unfold hartleyExampleV75
  exact (delta_mem_one h hh).add ((delta_shift_mem_candidate h hh (basisVec j)).const_smul (t:ℂ))

/-- The actual physical symbol of the printed example. -/
theorem hartleyExample_symbol_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (t : ℝ) (j : Fin d) (y : Frequency d) :
    jointHartley h (hartleyExampleV75 h t j) y = (1 + t*cas (h*y j):ℝ) := by
  have hf := hartleyExample_mem_v75_candidate h hh t j
  have hg := delta_shift_mem_candidate h hh (basisVec j)
  have R := (reflection_sequence_linear_candidate d).1
  have E : phi (hartleyExampleV75 h t j) = delta h 0 + (t:ℂ) • phi (delta h (basisVec j)) := by
    unfold hartleyExampleV75
    rw [R.1,R.2,phi_delta_zero]
  rw [joint_operator_weighted_l1 h hh _ hf,E,
    fourier_add_absolute_candidate h hh _ _ (delta_mem_one h hh) ((phi_mem_one h hh _ hg).const_smul (t:ℂ))]
  simp only [Pi.add_apply,fourier_delta_zero_candidate h hh,fourier_smul_v36_candidate]
  rw [← joint_operator_weighted_l1 h hh _ hg,joint_delta_pair_kernel_candidate h hh,basis_phase_candidate]
  push_cast
  rfl

/-- The global cosine parametrization is used only to find a zero in the
fundamental physical box, including the threshold itself. -/
theorem cas_shift_v75_candidate (x : ℝ) : cas x = Real.sqrt 2*Real.cos (x-Real.pi/4) := by
  rw [Real.cos_sub,Real.cos_pi_div_four,Real.sin_pi_div_four]
  unfold cas
  calc
    Real.cos x + Real.sin x = (2:ℝ)/2*(Real.cos x+Real.sin x) := by ring
    _ = (Real.sqrt 2)^2/2*(Real.cos x+Real.sin x) := by rw [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
    _ = _ := by ring

theorem constant_frequency_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (x : ℝ)
    (hx : -Real.pi ≤ x ∧ x ≤ Real.pi) : (fun _ : Fin d => x/h) ∈ box d h := by
  constructor <;> intro j
  · exact (div_le_div_iff_of_pos_right hh).mpr hx.1
  · exact (div_le_div_iff_of_pos_right hh).mpr hx.2

theorem hartleyExample_nonzero_iff_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (t : ℝ) (j : Fin d) :
    (∀ y ∈ box d h, jointHartley h (hartleyExampleV75 h t j) y ≠ 0) ↔ Real.sqrt 2*|t| < 1 := by
  constructor
  · intro H
    by_contra! ht
    have hrt : Real.sqrt 2*t ≠ 0 := by
      intro E
      have T : t = 0 := (mul_eq_zero.mp E).resolve_left (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))
      have bad : (1 : ℝ) ≤ 0 := by
        simpa only [T, abs_zero, mul_zero] using ht
      exact (not_le_of_gt zero_lt_one) bad
    let z := -1/(Real.sqrt 2*t)
    have hz : |z| ≤ 1 := by
      dsimp [z]
      rw [abs_div,abs_neg,abs_one,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (div_le_iff₀ (by exact lt_of_lt_of_le zero_lt_one ht : 0 < Real.sqrt 2*|t|)).mpr (by simpa using ht)
    have hzz := abs_le.mp hz
    let θ := Real.pi/4-Real.arccos z
    have hθ : -Real.pi ≤ θ ∧ θ ≤ Real.pi := by
      dsimp [θ]
      constructor <;> linarith [Real.arccos_nonneg z,Real.arccos_le_pi z,Real.pi_pos]
    let y : Frequency d := fun _ => θ/h
    have hy : y ∈ box d h := constant_frequency_v75_candidate h hh θ hθ
    apply H y hy
    rw [hartleyExample_symbol_v75_candidate h hh t j,show h*y j = θ by dsimp [y]; field_simp [hh.ne'],cas_shift_v75_candidate]
    have C : Real.cos (θ-Real.pi/4) = z := by
      rw [show θ-Real.pi/4 = -Real.arccos z by dsimp [θ]; ring,Real.cos_neg,Real.cos_arccos hzz.1 hzz.2]
    rw [C]
    have E : 1+t*(Real.sqrt 2*z) = 0 := by
      dsimp [z]
      calc
        1 + t * (Real.sqrt 2 * (-1 / (Real.sqrt 2 * t))) =
            1 + (-1) * ((Real.sqrt 2 * t) * (Real.sqrt 2 * t)⁻¹) := by
              rw [div_eq_mul_inv]
              ring
        _ = 0 := by rw [mul_inv_cancel₀ hrt]; norm_num
    exact_mod_cast E
  · intro H y hy E
    rw [hartleyExample_symbol_v75_candidate h hh t j] at E
    have e : 1+t*cas (h*y j) = 0 := by exact_mod_cast E
    have A : |t*cas (h*y j)| ≤ Real.sqrt 2*|t| := by
      rw [abs_mul,mul_comm (Real.sqrt 2)]
      exact mul_le_mul_of_nonneg_left (cas_abs_bound _) (abs_nonneg _)
    rw [show t*cas (h*y j) = -1 by linarith,abs_neg,abs_one] at A
    exact (not_lt_of_ge A) H

/-- Exact transported norm of the perturbing atom. -/
theorem phi_atom_norm_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (m : Lattice d) (hm : m ≠ 0) :
    seqNorm h 1 (phi (delta h m)) = ENNReal.ofReal (Real.sqrt 2) := by
  classical
  let x : Fin 2 → Lattice d := ![m,-m]
  let c : Fin 2 → ℂ := ![a,b]
  have hd : m ≠ -m := fun E => hm (lattice_eq_neg_v62_candidate m E)
  have hx : Function.Injective x := by
    intro i j H
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      first
      | exact hd H
      | exact hd H.symm
  have E : phi (delta h m) = fun n => ∑ i, c i*delta h (x i) n := by
    funext n
    have H : -n=m ↔ n= -m := by constructor <;> intro E <;> simpa using congrArg Neg.neg E
    simp [phi,mix,x,c,Fin.sum_univ_succ,delta,H]
  rw [E,indexed_atom_norm_v71_candidate h hh x hx c]
  simp only [c,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.sum_univ_zero,add_zero,
    reflection_coeff_norm_candidate.1,reflection_coeff_norm_candidate.2]
  congr 1; ring

/-- A physical extremal frequency gives exactly the negative perturbation norm. -/
theorem perturbation_extremal_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (t : ℝ) (j : Fin d) :
    ∃ y ∈ box d h, t*cas (h*y j) = -(Real.sqrt 2*|t|) := by
  let θ := if 0 ≤ t then -3*Real.pi/4 else Real.pi/4
  have hθ : -Real.pi ≤ θ ∧ θ ≤ Real.pi := by
    dsimp [θ]; split_ifs <;> constructor <;> linarith [Real.pi_pos]
  refine ⟨fun _ => θ/h,constant_frequency_v75_candidate h hh θ hθ,?_⟩
  rw [show h*(θ/h) = θ by field_simp [hh.ne']]
  dsimp [θ]
  split_ifs with ht
  · rw [cas_shift_v75_candidate,show -3*Real.pi/4-Real.pi/4 = -Real.pi by ring,Real.cos_neg,Real.cos_pi,abs_of_nonneg ht]
    ring
  · rw [cas_quarter_pi,abs_of_neg (lt_of_not_ge ht)]; ring

/-- Invertibility of the printed real one-parameter example, including the
sharp noninvertible boundary. -/
theorem hartleyExample_invertible_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (t : ℝ) (j : Fin d) :
    (∃ g : Seq d, SeqMem h 1 g ∧ convH h (hartleyExampleV75 h t j) g = delta h 0 ∧
      convH h g (hartleyExampleV75 h t j) = delta h 0) ↔ Real.sqrt 2*|t| < 1 := by
  have hd : 0 < d := Nat.zero_lt_of_lt j.isLt
  exact (wiener_v72_candidate d h _ hd hh (hartleyExample_mem_v75_candidate h hh t j)).trans
    (hartleyExample_nonzero_iff_v75_candidate h hh t j)

/-- Instantiate the previous extremal-character inverse norm argument on the
actual lattice example. No Poisson-series computation is needed. -/
theorem hartleyExample_inverse_norm_v75_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (t : ℝ) (j : Fin d)
    (g : Seq d) (hg : SeqMem h 1 g) (ht : Real.sqrt 2*|t| < 1)
    (hinv : convH h (hartleyExampleV75 h t j) g = delta h 0) :
    transportedL1 h g = ENNReal.ofReal (1/(1-Real.sqrt 2*|t|)) := by
  let m := basisVec j
  have hm : m ≠ 0 := by intro E; have J := congrFun E j; simp [m,basisVec] at J
  have hm1 := delta_shift_mem_candidate h hh m
  let D := hartleyL1Coefficients h hh (delta h m) hm1
  let x := (t:ℂ) • D
  let u := hartleyL1Coefficients h hh g hg
  have hD : ‖D‖ = Real.sqrt 2 := by
    have E := hartleyL1_norm_candidate h hh (delta h m) hm1
    rw [transportedL1,phi_atom_norm_v75_candidate h hh m hm] at E
    have J := congrArg ENNReal.toReal E
    simpa [D,ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using J
  have hx : ‖x‖ = Real.sqrt 2*|t| := by
    rw [show x = (t:ℂ) • D from rfl,norm_smul,hD,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  obtain ⟨y,hy,hext⟩ := perturbation_extremal_v75_candidate h hh t j
  let χ := heatFourierEval h hh y
  have hχ := fourier_eval_character_v75_candidate h hh y
  have hxval : χ x = -(‖x‖:ℂ) := by
    have E : χ D = jointHartley h (delta h m) y := by
      change fourier h (physicalL1Sequence h (hartleyL1Coefficients h hh (delta h m) hm1)) y = _
      rw [hartleyL1Coefficients,physicalL1_left_candidate,joint_operator_weighted_l1 h hh _ hm1]
    rw [show x = (t:ℂ) • D from rfl,map_smul,smul_eq_mul,E,joint_delta_pair_kernel_candidate h hh,basis_phase_candidate,hx]
    exact_mod_cast hext
  have hF : hartleyL1Coefficients h hh (hartleyExampleV75 h t j) (hartleyExample_mem_v75_candidate h hh t j) = physicalL1Unit h hh+x := by
    apply physicalL1Sequence_injective_candidate h hh
    simp only [hartleyL1Coefficients,physicalL1_left_candidate,physicalL1_add_v48_candidate,physicalL1Unit]
    rw [show x = (t:ℂ) • D from rfl,physicalL1_smul_v48_candidate]
    dsimp [D,hartleyL1Coefficients]
    rw [physicalL1_left_candidate]
    unfold hartleyExampleV75
    rw [(reflection_sequence_linear_candidate d).1.1,(reflection_sequence_linear_candidate d).1.2,phi_delta_zero]
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, m]
  have hprod := hartley_product_carrier_v56_candidate h hh _ g (hartleyExample_mem_v75_candidate h hh t j) hg
  have hprod' : physicalL1Product h hh (physicalL1Unit h hh+x) u = physicalL1Unit h hh := by
    rw [← hF,show u = hartleyL1Coefficients h hh g hg from rfl,← hprod]
    apply physicalL1Sequence_injective_candidate h hh
    simp only [hartleyL1Coefficients,physicalL1Unit,physicalL1_left_candidate,hinv,phi_delta_zero]
  have H := inverse_norm_extremal_character_v73_candidate h hh x u (by rw [hx]; exact ht) χ hχ.1 hχ.2 hxval hprod'
  rw [hx] at H
  rw [← hartleyL1_norm_candidate h hh g hg,show hartleyL1Coefficients h hh g hg = u from rfl,H]

end Hartley
