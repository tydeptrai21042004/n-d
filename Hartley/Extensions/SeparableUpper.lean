import Hartley.Extensions.SeparableEndpoint
import Hartley.Extensions.FourierBanach

open MeasureTheory
open scoped BigOperators ENNReal
namespace Hartley

/-! The sharp separable endpoint via successive coordinate transports.
Each transport of a reflection-equivariant bilinear product costs 2, not
(sqrt 2)^3. The proof uses the original infinite convolution, not a sampled grid. -/

def coordReflect {d : ℕ} (j : Fin d) (f : Seq d) : Seq d := fun n => f (flip j n)

theorem coord_flip_sub_candidate {d : ℕ} (j : Fin d) (x y : Lattice d) :
    flip j (x-y) = flip j x - flip j y := by
  funext k
  by_cases hk : k=j
  · simp [flip,hk,Pi.sub_apply,sub_eq_add_neg,neg_add_rev,add_comm]
  · simp [flip,hk,Pi.sub_apply]

theorem coordReflect_norm_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (p : ℝ≥0∞)
    (hp : p ≠ 0) (j : Fin d) (f : Seq d) :
    seqNorm h p (coordReflect j f) = seqNorm h p f := by
  rw [seqNorm_weight h hh p,seqNorm_weight h hh p,seqNorm_one_count,seqNorm_one_count]
  congr 1
  exact count_norm_equiv f (involutionEquiv (flip j) (flip_involutive j)) p hp

theorem coordReflect_mem_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (j : Fin d)
    (f : Seq d) (hf : SeqMem h 1 f) : SeqMem h 1 (coordReflect j f) := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable,?_⟩
  change seqNorm h 1 (coordReflect j f) < ⊤
  rw [coordReflect_norm_candidate h hh 1 one_ne_zero]
  exact hf.2

theorem convF_coord_covariant_candidate {d : ℕ} (h : ℝ) (j : Fin d) (f g : Seq d) :
    coordReflect j (convF h f g) = convF h (coordReflect j f) (coordReflect j g) := by
  funext n
  unfold coordReflect convF
  congr 1
  calc
    _ = ∑' m, f (flip j m) * g (flip j n - flip j m) :=
      ((involutionEquiv (flip j) (flip_involutive j)).tsum_eq
        (fun m => f m * g (flip j n-m))).symm
    _ = _ := by simp only [coord_flip_sub_candidate]

noncomputable def coordFold {d : ℕ} (l : List (Fin d)) (f : Seq d) : Seq d :=
  l.foldl (fun g j => mix (flip j) g) f
noncomputable def coordFoldInv {d : ℕ} (l : List (Fin d)) (f : Seq d) : Seq d :=
  l.reverse.foldl (fun g j => unmix (flip j) g) f
noncomputable def partialSep {d : ℕ} (l : List (Fin d)) (h : ℝ) (f g : Seq d) : Seq d :=
  coordFoldInv l (convF h (coordFold l f) (coordFold l g))

theorem coordFold_mem_candidate {d : ℕ} (l : List (Fin d)) (h : ℝ) (hh : 0 < h)
    (f : Seq d) (hf : SeqMem h 1 f) : SeqMem h 1 (coordFold l f) := by
  apply summable_seqMem_one h hh
  exact fold_summable_norm (fun j => mix (flip j))
    (fun j g hg => mix_summable_norm (flip j) (flip_involutive j) g hg) l f
    (seqMem_one_summable h hh f hf)

theorem coordFold_linear_candidate {d : ℕ} (l : List (Fin d)) :
    SequenceLinear (coordFold l) ∧ SequenceLinear (coordFoldInv l) :=
  ⟨fold_sequence_linear_candidate (fun j => mix (flip j)) (fun j => mix_sequence_linear_candidate (flip j)) l,
   fold_sequence_linear_candidate (fun j => unmix (flip j)) (fun j => unmix_sequence_linear_candidate (flip j)) l.reverse⟩

theorem coordFold_covariant_candidate {d : ℕ} (l : List (Fin d)) (j : Fin d) (f : Seq d) :
    coordReflect j (l.foldl (fun g k => mix (flip k) g) f) =
      l.foldl (fun g k => mix (flip k) g) (coordReflect j f) := by
  induction l generalizing f with
  | nil => rfl
  | cons k l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    funext n
    simp [coordReflect,mix,flip_comm j k n]

theorem coordInvFold_covariant_candidate {d : ℕ} (l : List (Fin d)) (j : Fin d) (f : Seq d) :
    coordReflect j (l.foldl (fun g k => unmix (flip k) g) f) =
      l.foldl (fun g k => unmix (flip k) g) (coordReflect j f) := by
  induction l generalizing f with
  | nil => rfl
  | cons k l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    funext n
    simp [coordReflect,unmix,flip_comm j k n]

theorem partialSep_covariant_candidate {d : ℕ} (l : List (Fin d)) (h : ℝ) (j : Fin d)
    (f g : Seq d) : coordReflect j (partialSep l h f g) =
      partialSep l h (coordReflect j f) (coordReflect j g) := by
  unfold partialSep coordFoldInv coordFold
  rw [coordInvFold_covariant_candidate,convF_coord_covariant_candidate,
    coordFold_covariant_candidate,coordFold_covariant_candidate]

theorem partialSep_comm_candidate {d : ℕ} (l : List (Fin d)) (h : ℝ) (f g : Seq d) :
    partialSep l h f g = partialSep l h g f := by
  unfold partialSep
  rw [convF_comm_series]

theorem partialSep_add_left_candidate {d : ℕ} (l : List (Fin d)) (h : ℝ) (hh : 0 < h)
    (f g k : Seq d) (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) (hk : SeqMem h 1 k) :
    partialSep l h (f+g) k = partialSep l h f k + partialSep l h g k := by
  obtain ⟨F,G⟩ := coordFold_linear_candidate l
  unfold partialSep
  rw [F.1,convF_add_left_candidate h hh _ _ _ (coordFold_mem_candidate l h hh f hf)
    (coordFold_mem_candidate l h hh g hg) (coordFold_mem_candidate l h hh k hk),G.1]

theorem partialSep_smul_left_candidate {d : ℕ} (l : List (Fin d)) (h : ℝ) (c : ℂ) (f g : Seq d) :
    partialSep l h (c • f) g = c • partialSep l h f g := by
  obtain ⟨F,G⟩ := coordFold_linear_candidate l
  unfold partialSep
  rw [F.2,convF_smul_left_candidate,G.2]

theorem partialSep_add_right_candidate {d : ℕ} (l : List (Fin d)) (h : ℝ) (hh : 0 < h)
    (f g k : Seq d) (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) (hk : SeqMem h 1 k) :
    partialSep l h f (g+k) = partialSep l h f g + partialSep l h f k := by
  rw [partialSep_comm_candidate l h f (g+k),partialSep_add_left_candidate l h hh g k f hg hk hf,
    partialSep_comm_candidate l h g f,partialSep_comm_candidate l h k f]

theorem partialSep_smul_right_candidate {d : ℕ} (l : List (Fin d)) (h : ℝ) (c : ℂ) (f g : Seq d) :
    partialSep l h f (c • g) = c • partialSep l h f g := by
  rw [partialSep_comm_candidate l h f (c • g),partialSep_smul_left_candidate,
    partialSep_comm_candidate l h g f]

theorem partialSep_cons_candidate {d : ℕ} (l : List (Fin d)) (j : Fin d) (h : ℝ) (f g : Seq d) :
    partialSep (j::l) h f g = unmix (flip j) (partialSep l h (mix (flip j) f) (mix (flip j) g)) := by
  simp only [partialSep,coordFold,coordFoldInv,List.foldl_cons,List.reverse_cons,
    List.foldl_append,List.foldl_nil]

/-- Algebraic cancellation of all eight coefficients in a single transport. -/
theorem coord_transport_scalar_candidate (A B C D : ℂ) :
    b*(a*a*A+a*b*B+b*a*C+b*b*D)+a*(a*a*D+a*b*C+b*a*B+b*b*A) =
      (A+B+C-D)/2 := by
  apply Complex.ext <;> norm_num [a,b,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring

/-- Four-term identity for the actual partial transport, on the full l1 domain. -/
theorem partialSep_four_terms_candidate {d : ℕ} (l : List (Fin d)) (j : Fin d)
    (h : ℝ) (hh : 0 < h) (f g : Seq d) (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) :
    partialSep (j::l) h f g = fun n => (partialSep l h f g n +
      partialSep l h f (coordReflect j g) n + partialSep l h (coordReflect j f) g n -
      partialSep l h (coordReflect j f) (coordReflect j g) n)/2 := by
  let R := coordReflect j
  let B := partialSep l h
  have hfR := coordReflect_mem_candidate h hh j f hf
  have hgR := coordReflect_mem_candidate h hh j g hg
  have M (u : Seq d) : mix (flip j) u = a • u + b • R u := rfl
  have RR (u : Seq d) : R (R u) = u := by
    funext n; exact congrArg u (flip_involutive j n)
  have E (u v : Seq d) (hu : SeqMem h 1 u) (hv : SeqMem h 1 v)
      (huR : SeqMem h 1 (R u)) (hvR : SeqMem h 1 (R v)) (n : Lattice d) :
      B (mix (flip j) u) (mix (flip j) v) n =
        a*a*B u v n + a*b*B u (R v) n + b*a*B (R u) v n + b*b*B (R u) (R v) n := by
    dsimp only [B]
    rw [M,M,partialSep_add_left_candidate l h hh _ _ _ (hu.const_smul a) (huR.const_smul b)
      ((hv.const_smul a).add (hvR.const_smul b))]
    simp only [partialSep_smul_left_candidate,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [partialSep_add_right_candidate l h hh u _ _ hu (hv.const_smul a) (hvR.const_smul b),
      partialSep_add_right_candidate l h hh (R u) _ _ huR (hv.const_smul a) (hvR.const_smul b)]
    simp only [partialSep_smul_right_candidate,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have C (u : Seq d) : R (mix (flip j) u) = mix (flip j) (R u) := by
    funext n; rfl
  rw [partialSep_cons_candidate]
  funext n
  change b * B (mix (flip j) f) (mix (flip j) g) n +
    a * R (B (mix (flip j) f) (mix (flip j) g)) n = _
  have V : R (B (mix (flip j) f) (mix (flip j) g)) =
      B (mix (flip j) (R f)) (mix (flip j) (R g)) := by
    have Cf : coordReflect j (mix (flip j) f) =
        mix (flip j) (coordReflect j f) := C f
    have Cg : coordReflect j (mix (flip j) g) =
        mix (flip j) (coordReflect j g) := C g
    dsimp only [R,B]
    rw [partialSep_covariant_candidate,Cf,Cg]
  rw [V,E f g hf hg hfR hgR n,E (R f) (R g) hfR hgR (by rw [RR]; exact hf) (by rw [RR]; exact hg) n,
    RR,RR]
  exact coord_transport_scalar_candidate _ _ _ _

/-- Successive four-term bounds, starting with classical Young at spacing h. -/
theorem partialSep_one_one_bound_candidate {d : ℕ} (l : List (Fin d)) (h : ℝ) (hh : 0 < h)
    (f g : Seq d) (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) :
    seqNorm h 1 (partialSep l h f g) ≤ (2:ℝ≥0∞)^l.length * (seqNorm h 1 f * seqNorm h 1 g) := by
  induction l generalizing f g with
  | nil => simpa [partialSep,coordFold,coordFoldInv] using
      fourier_young_bound h hh 1 1 1 (by simp [Targets.YoungAdmissible]) f g hf hg
  | cons j l ih =>
    have F := coordReflect_mem_candidate h hh j f hf
    have G := coordReflect_mem_candidate h hh j g hg
    have NF := coordReflect_norm_candidate h hh 1 one_ne_zero j f
    have NG := coordReflect_norm_candidate h hh 1 one_ne_zero j g
    rw [partialSep_four_terms_candidate l j h hh f g hf hg]
    have H := four_half_norm_bound h 1 le_rfl _ _ _ _ _ (ih f g hf hg)
      (by simpa only [NG] using ih f (coordReflect j g) hf G)
      (by simpa only [NF] using ih (coordReflect j f) g F hg)
      (by simpa only [NF,NG] using ih (coordReflect j f) (coordReflect j g) F G)
    exact H.trans_eq (by simp only [List.length_cons,pow_succ]; ac_rfl)

theorem sep_one_one_upper_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) :
    seqNorm h 1 (convSep h f g) ≤ (2:ℝ≥0∞)^d * (seqNorm h 1 f * seqNorm h 1 g) := by
  simpa [partialSep,coordFold,coordFoldInv,convSep,tensorPhi,tensorPhiInv] using
    partialSep_one_one_bound_candidate (List.ofFn (fun j : Fin d => j)) h hh f g hf hg

theorem sep_one_one_sharp_candidate (d : ℕ) (h : ℝ) (hh : 0 < h) :
    Targets.K (@convSep d) h 1 1 1 = (2:ℝ≥0∞)^d ∧
    Targets.KFull (@convSep d) h 1 1 1 = (2:ℝ≥0∞)^d := by
  have U := KFull_le_of_bound (@convSep d) h hh 1 1 1 (by simp [Targets.YoungAdmissible])
    ((2:ℝ≥0∞)^d) (fun f g hf hg => sep_one_one_upper_candidate h hh f g hf hg)
  have E : Targets.K (@convSep d) h 1 1 1 ≤ Targets.KFull (@convSep d) h 1 1 1 := by
    unfold Targets.K Targets.KFull
    apply iSup_le; intro f
    apply iSup_le; intro g
    have hf : (f.val : Seq d) ≠ 0 := by
      intro H; apply f.property; ext n; exact congrFun H n
    have hg : (g.val : Seq d) ≠ 0 := by
      intro H; apply g.property; ext n; exact congrFun H n
    exact le_iSup_of_le ⟨f.val,hf,finsupp_seqMem h hh 1 one_ne_zero f.val⟩
      (le_iSup_of_le ⟨g.val,hg,finsupp_seqMem h hh 1 one_ne_zero g.val⟩ le_rfl)
  have L := sep_one_one_lower_candidate d h hh
  exact ⟨le_antisymm (E.trans U) L,le_antisymm U (L.trans E)⟩

/-- Six exact constant clauses, now including the separable endpoint. -/
theorem sharp_endpoint_subset_v39_candidate {d : ℕ} (hd : 0 < d) (h : ℝ) (hh : 0 < h) :
    Targets.K (@convH d) h 1 1 1 = 2 ∧ Targets.K (@convHF d) h 1 1 1 = 2 ∧
    Targets.K (@convSep d) h 1 1 1 = (2:ℝ≥0∞)^d ∧
    Targets.K (@convH d) h 1 ⊤ ⊤ = 2 ∧ Targets.K (@convHF d) h 1 ⊤ ⊤ = 2 ∧
    Targets.K (@convHF d) h 1 2 2 = 1 := by
  obtain ⟨A,B,C,D,E⟩ := sharp_endpoint_subset_v36_candidate hd h hh
  exact ⟨A,B,(sep_one_one_sharp_candidate d h hh).1,C,D,E⟩

end Hartley
