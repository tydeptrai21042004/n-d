import Hartley.ReflectionWitness
import Hartley.TensorExtremizers

open MeasureTheory
open scoped BigOperators ENNReal
namespace Hartley

/-- Coordinatewise product of arbitrary one-dimensional factors. -/
noncomputable def coordProduct {d : ℕ} (F : Fin d → ℤ → ℂ) : Seq d :=
  fun n => ∏ j, F j (n j)

/-- One coordinate mixture changes exactly one factor, leaving the others
unchanged. This covers both coefficient orders. -/
theorem coordProduct_mix_candidate {d : ℕ} (F : Fin d → ℤ → ℂ)
    (j : Fin d) (u v : ℂ) :
    (fun n => u * coordProduct F n + v * coordProduct F (flip j n)) =
      coordProduct (Function.update F j (fun k => u * F j k + v * F j (-k))) := by
  classical
  funext n
  unfold coordProduct
  let S := (Finset.univ : Finset (Fin d)).erase j
  have hj : j ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
  have E (G : Fin d → ℂ) : (∏ i, G i) = G j * ∏ i ∈ S, G i := by
    exact (Finset.mul_prod_erase _ _ hj).symm
  rw [E (fun i => F i (n i)), E (fun i => F i (flip j n i)),
    E (fun i => Function.update F j (fun k => u * F j k + v * F j (-k)) i (n i))]
  have H : (∏ i ∈ S, F i (flip j n i)) = ∏ i ∈ S, F i (n i) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [flip, (Finset.mem_erase.mp hi).1]
  have J : (∏ i ∈ S, Function.update F j (fun k => u * F j k + v * F j (-k)) i (n i)) = ∏ i ∈ S, F i (n i) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [H,J]
  simp only [flip, if_pos rfl, Function.update_self]
  ring

/-- A nodup coordinate list acts independently on its indexed factors. -/
theorem coordProduct_fold_candidate {d : ℕ} (l : List (Fin d)) (hl : l.Nodup)
    (F : Fin d → ℤ → ℂ) (u v : ℂ) :
    l.foldl (fun g j n => u*g n+v*g (flip j n)) (coordProduct F) =
      coordProduct (fun j k => if j ∈ l then u*F j k+v*F j (-k) else F j k) := by
  classical
  induction l generalizing F with
  | nil => simp [coordProduct]
  | cons j l ih =>
    have H := List.nodup_cons.mp hl
    rw [List.foldl_cons, coordProduct_mix_candidate, ih H.2]
    congr 1
    funext i k
    by_cases E : i = j
    · subst i
      simp [H.1]
    · simp [E, Function.update_of_ne E]

/-- If the one-dimensional factors have the indicated images, the actual
multidimensional reflection fold has their tensor image. -/
theorem tensor_reflection_image_candidate (d : ℕ) (f g : FinSeq 1)
    (H : phi (f : Seq 1) = (g : Seq 1)) :
    tensorPhi (tensorWitness d f : Seq d) = (tensorWitness d g : Seq d) := by
  classical
  let F : Fin d → ℤ → ℂ := fun _ k => f (fun _ => k)
  have E : (tensorWitness d f : Seq d) = coordProduct F := by
    funext n; exact tensorWitness_apply f n
  unfold tensorPhi
  rw [E]
  have hl : (List.ofFn (fun j : Fin d => j)).Nodup := by
    change (List.ofFn (fun j : Fin d => j)).Pairwise (fun i j => i ≠ j)
    rw [List.pairwise_ofFn]
    intro i j hij
    exact ne_of_lt hij
  have J := coordProduct_fold_candidate (List.ofFn (fun j : Fin d => j)) hl F a b
  change _ = _ at J
  rw [show (fun g : Seq d => fun j : Fin d => mix (flip j) g) = (fun g j n => a*g n+b*g (flip j n)) by rfl, J]
  funext n
  rw [tensorWitness_apply]
  unfold coordProduct
  apply Finset.prod_congr rfl
  intro j hj
  have K := congrFun H (fun _ => n j)
  simpa [F,phi,mix] using K

theorem tensor_reflection_inv_image_candidate (d : ℕ) (f g : FinSeq 1)
    (H : phiInv (f : Seq 1) = (g : Seq 1)) :
    tensorPhiInv (tensorWitness d f : Seq d) = (tensorWitness d g : Seq d) := by
  have E : phi (g : Seq 1) = (f : Seq 1) := by rw [← H, phi_inverse']
  have J := tensor_reflection_image_candidate d g f E
  rw [← J,tensor_inverse]

/-- Infinity tensor norm with an explicit attaining one-dimensional entry.
The input is the genuine counting norm, not a finite-grid approximation. -/
theorem tensor_seq_top_attaining_candidate (d : ℕ) (f : FinSeq 1)
    (m : Lattice 1) (hm : seqNorm 1 ⊤ f = ‖f m‖ₑ) :
    seqNorm 1 ⊤ (tensorWitness d f) = (seqNorm 1 ⊤ f)^d := by
  classical
  have E (n : Lattice d) : ‖tensorWitness d f n‖ₑ = ∏ j, ‖f (fun _ => n j)‖ₑ := by
    rw [tensorWitness_apply]
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => rw [Finset.prod_insert hj, Finset.prod_insert hj, enorm_mul, ih]
  rw [lattice_norm_top 1 (by norm_num)]
  apply le_antisymm
  · apply iSup_le
    intro n
    rw [E]
    calc
      _ ≤ ∏ _j : Fin d, seqNorm 1 ⊤ f := by
        apply Finset.prod_le_prod'
        intro j hj
        rw [lattice_norm_top 1 (by norm_num)]
        exact le_iSup (fun k => ‖f k‖ₑ) _
      _ = _ := by simp
  · have K := le_iSup (fun n : Lattice d => ‖tensorWitness d f n‖ₑ) (fun _ => m 0)
    rw [E] at K
    have hm' : (fun _ : Fin 1 => m 0) = m := by
      funext j; rw [show j = 0 from Subsingleton.elim _ _]
    simpa [hm', ← hm] using K

/-- Every finitely supported sequence attains its counting infinity norm. -/
theorem finsupp_top_attaining_candidate (f : FinSeq 1) (hf : f ≠ 0) :
    ∃ m : Lattice 1, seqNorm 1 ⊤ f = ‖f m‖ₑ := by
  classical
  have hs : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf
  obtain ⟨m,hm,H⟩ := Finset.exists_max_image f.support (fun n => ‖f n‖ₑ) hs
  refine ⟨m,?_⟩
  rw [lattice_norm_top 1 (by norm_num)]
  apply le_antisymm (iSup_le fun n => ?_) (le_iSup (fun n => ‖f n‖ₑ) m)
  by_cases hn : n ∈ f.support
  · exact H n hn
  · simp [Finsupp.notMem_support_iff.mp hn]

theorem tensor_seqNorm_all_candidate (d : ℕ) (f : FinSeq 1) (hf : f ≠ 0)
    (p : ℝ≥0∞) (hp : p ≠ 0) :
    seqNorm 1 p (tensorWitness d f) = (seqNorm 1 p f)^d := by
  by_cases ht : p = ⊤
  · subst p
    obtain ⟨m,hm⟩ := finsupp_top_attaining_candidate f hf
    exact tensor_seq_top_attaining_candidate d f m hm
  · exact tensorWitness_seqNorm f p hp ht

/-- Transfer an actual one-dimensional norm attaining witness to a tensor
reflection, including physical lattice weight and the infinity endpoint. -/
theorem tensor_reflection_witness_bound_candidate (B : Seq d → Seq d)
    (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞) (hp : p ≠ 0) (f g : FinSeq 1)
    (hf : f ≠ 0) (hg : g ≠ 0) (H : B (tensorWitness d f) = (tensorWitness d g : Seq d))
    (J : seqNorm 1 p g = reflectionBound p * seqNorm 1 p f) :
    (reflectionBound p)^d ≤ Targets.PhiNorm B h p := by
  apply phiNorm_ge_witness_candidate B h hh p hp (tensorWitness d f)
  · intro E
    apply tensorWitness_nonzero d f hf
    ext n
    exact congrFun E n
  · rw [H, seqNorm_weight h hh,seqNorm_weight h hh,
      tensor_seqNorm_all_candidate d g hg p hp,tensor_seqNorm_all_candidate d f hf p hp,J,mul_pow]
    ac_rfl

/-- Both tensor sharpness witnesses: one point for p≤2; the inverse image
of a point for p≥2. -/
theorem tensor_reflection_sharp_candidate (d : ℕ) (hd : 0 < d) (h : ℝ) (hh : 0 < h)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    Targets.PhiNorm (@tensorPhi d) h p = (reflectionBound p)^d ∧
    Targets.PhiNorm (@tensorPhiInv d) h p = (reflectionBound p)^d := by
  classical
  have hp0 := ne_of_gt (zero_lt_one.trans_le hp)
  let m : Lattice 1 := fun _ => 1
  have hm : m ≠ -m := by intro E; have K := congrFun E 0; norm_num [m] at K
  let P : FinSeq 1 := Finsupp.single m 1
  let A : FinSeq 1 := spreadWitness m a b
  let B : FinSeq 1 := spreadWitness m b a
  have hP : P ≠ 0 := by intro E; have K := congrArg (fun f : FinSeq 1 => f m) E; simp [P] at K
  have ha : a ≠ 0 := by intro E; have K := congrArg Complex.re E; norm_num [a] at K
  have hb : b ≠ 0 := by intro E; have K := congrArg Complex.re E; norm_num [b] at K
  have hA : A ≠ 0 := fun E => spreadWitness_nonzero_candidate m hm a b ha (by rw [show A = 0 from E]; rfl)
  have hB : B ≠ 0 := fun E => spreadWitness_nonzero_candidate m hm b a hb (by rw [show B = 0 from E]; rfl)
  have PA : phi (P : Seq 1) = A := phi_point_candidate m
  have PB : phiInv (P : Seq 1) = B := phiInv_point_candidate m
  have AP : phiInv (A : Seq 1) = P := by rw [← PA,phi_inverse]
  have BP : phi (B : Seq 1) = P := by rw [← PB,phi_inverse']
  have NP : seqNorm 1 p P = 1 := unit_point_norm p hp0 m
  have NA : seqNorm 1 p A = spreadNorm p := spread_norm_all_candidate m hm a b coeff_norm_rpow_candidate.1 coeff_norm_rpow_candidate.2 p hp0
  have NB : seqNorm 1 p B = spreadNorm p := spread_norm_all_candidate m hm b a coeff_norm_rpow_candidate.2 coeff_norm_rpow_candidate.1 p hp0
  have U := phiNorm_upper_candidate (@tensorPhi d) h hh p hp0 ((reflectionBound p)^d) (fun f => (reflection_upper_all_candidate h hh p hp0 f).2.2.1)
  have V := phiNorm_upper_candidate (@tensorPhiInv d) h hh p hp0 ((reflectionBound p)^d) (fun f => (reflection_upper_all_candidate h hh p hp0 f).2.2.2)
  by_cases hp2 : p ≤ 2
  · have T := reciprocal_antitone_candidate hp0 hp2
    rw [show Targets.reciprocal 2 = 1/2 by norm_num [Targets.reciprocal]] at T
    have H : reflectionBound p = spreadNorm p := by unfold reflectionBound spreadNorm; rw [abs_of_nonneg (sub_nonneg.mpr T)]
    refine ⟨le_antisymm U ?_,le_antisymm V ?_⟩
    · exact tensor_reflection_witness_bound_candidate tensorPhi h hh p hp0 P A hP hA (tensor_reflection_image_candidate d P A PA) (by rw [NP,NA,H,mul_one])
    · exact tensor_reflection_witness_bound_candidate tensorPhiInv h hh p hp0 P B hP hB (tensor_reflection_inv_image_candidate d P B PB) (by rw [NP,NB,H,mul_one])
  · have T := reciprocal_antitone_candidate (by norm_num : (2:ℝ≥0∞) ≠ 0) (le_of_lt (lt_of_not_ge hp2))
    rw [show Targets.reciprocal 2 = 1/2 by norm_num [Targets.reciprocal]] at T
    have H : reflectionBound p * spreadNorm p = 1 := by
      unfold reflectionBound spreadNorm
      rw [abs_of_nonpos (sub_nonpos.mpr T),← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),neg_add_cancel,ENNReal.rpow_zero]
    refine ⟨le_antisymm U ?_,le_antisymm V ?_⟩
    · exact tensor_reflection_witness_bound_candidate tensorPhi h hh p hp0 B P hB hP (tensor_reflection_image_candidate d B P BP) (by rw [NP,NB,H])
    · exact tensor_reflection_witness_bound_candidate tensorPhiInv h hh p hp0 A P hA hP (tensor_reflection_inv_image_candidate d A P AP) (by rw [NP,NA,H])

/-- Exact four operator norms as in thm:operator-form(iii). This does not
assert the Hilbert adjoint and extension clauses of that theorem. -/
theorem sharpPhiNorms_all_candidate : Targets.SharpPhiNorms := by
  intro d h p hd hh hp
  rw [← reflectionBound_real_candidate]
  exact ⟨(joint_reflection_sharp_candidate d hd h hh p hp).1,
    (joint_reflection_sharp_candidate d hd h hh p hp).2,
    (tensor_reflection_sharp_candidate d hd h hh p hp).1,
    (tensor_reflection_sharp_candidate d hd h hh p hp).2⟩

example : Targets.SharpPhiNorms := sharpPhiNorms_all_candidate
end Hartley
