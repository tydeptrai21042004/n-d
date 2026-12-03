import Hartley.Extensions.MixedEqualityV74

open scoped ENNReal BigOperators
namespace Hartley

/-- Sufficiency of every nonzero scalar point mass on the entire l2 domain. -/
theorem mixed_scalar_atom_equality_v74_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (m : Lattice d) (c : ℂ) (g : Seq d) (hg : SeqMem h 2 g) :
    seqNorm h 2 (convHF h (fun n => c*delta h m n) g) =
      seqNorm h 1 (fun n => c*delta h m n)*seqNorm h 2 g := by
  have E : convHF h (fun n => c*delta h m n) g = fun n => c*convHF h (delta h m) g n := by
    funext n
    unfold convHF
    simp_rw [mul_assoc c]
    rw [tsum_mul_left]
    ring
  rw [E,seqNorm_scalar,seqNorm_scalar,all_atom_norm_v71_candidate h hh,
    (mixed_delta_left_L2_v52_candidate h hh m g hg).2,mul_one]

/-- A nonzero finite first input is a scalar atom exactly when a nonzero
finite second input attains the sharp mixed (1,2,2) constant. -/
theorem mixed_equality_iff_v74_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : FinSeq d) (hf : f ≠ 0) (g : FinSeq d) (hg : g ≠ 0) :
    seqNorm h 2 (convHF h f g) = seqNorm h 1 f*seqNorm h 2 g ↔
      ∃ (m : Lattice d) (c : ℂ), c ≠ 0 ∧ (f : Seq d) = fun n => c*delta h m n := by
  classical
  constructor
  · intro H
    obtain ⟨m,hm⟩ := Finsupp.support_nonempty_iff.mpr hf
    have unique (n : Lattice d) (hn : n ∈ f.support) : n = m := by
      by_contra he
      have J := mixed_two_support_strict_v74_candidate h hh f g hg n m hn hm he
      rw [H] at J
      exact (lt_irrefl _) J
    let c := (h:ℂ)^d*f m
    have hz : (h:ℂ)^d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hh.ne')
    refine ⟨m,c,mul_ne_zero hz (Finsupp.mem_support_iff.mp hm),?_⟩
    funext n
    by_cases hn : n=m
    · subst n; simp [c,delta,hz]; field_simp [hz]
    · have hzero : f n = 0 := Finsupp.not_mem_support_iff.mp (fun H => hn (unique n H))
      simp [delta,hn,hzero]
  · rintro ⟨m,c,hc,E⟩
    rw [E]
    exact mixed_scalar_atom_equality_v74_candidate h hh m c g
      (finsupp_seqMem h hh 2 (by norm_num) g)

/-- Full printed sharp proposition with equality classification on its c00
domain. The sufficient direction also holds for arbitrary l2 second data. -/
def Targets.SharpAllV74 : Prop := Targets.SharpEndpoints ∧
  (∀ (d : ℕ) (h : ℝ), 0 < h → ∀ p q r, Targets.YoungAdmissible p q r →
    Targets.K (@convH d) h p q r = Targets.K (@convH d) 1 p q r ∧
    Targets.K (@convHF d) h p q r = Targets.K (@convHF d) 1 p q r ∧
    Targets.K (@convSep d) h p q r = Targets.K (@convSep d) 1 p q r) ∧
  (∀ (d : ℕ) (h : ℝ), 0 < h → ∀ m k : Lattice d,
    seqNorm h 1 (convH h (delta h m) (delta h k)) = (if m=0 ∨ k=0 ∨ m = -k then 1 else 2) ∧
    seqNorm h 1 (convHF h (delta h m) (delta h k)) =
      (if m=0 then 1 else if k=0 then ENNReal.ofReal (Real.sqrt 2)
        else if m=k ∨ m = -k then ENNReal.ofReal (1+Real.sqrt 2/2) else 2) ∧
    seqNorm h 1 (convSep h (delta h m) (delta h k)) =
      (2:ℝ≥0∞)^((Finset.univ.filter (fun j : Fin d => m j≠0 ∧ k j≠0 ∧ m j+k j≠0)).card)) ∧
  (∀ (d : ℕ) (h : ℝ), 0 < h → ∀ f g : FinSeq d, f ≠ 0 → g ≠ 0 →
    seqNorm h 2 (convH h f g) < ENNReal.ofReal (Real.sqrt 2)*seqNorm h 1 f*seqNorm h 2 g ∧
    (seqNorm h 2 (convHF h f g) = seqNorm h 1 f*seqNorm h 2 g ↔
      ∃ (m : Lattice d) (c : ℂ), c ≠ 0 ∧ (f : Seq d) = fun n => c*delta h m n)) ∧
  (∀ (d : ℕ) (h : ℝ), 0 < h → ∀ (m : Lattice d) (c : ℂ) (g : Seq d), SeqMem h 2 g →
    seqNorm h 2 (convHF h (fun n => c*delta h m n) g) = seqNorm h 1 (fun n => c*delta h m n)*seqNorm h 2 g)

theorem sharpAll_v74_candidate : Targets.SharpAllV74 := by
  refine ⟨sharpEndpoints_v56_candidate,?_,?_,?_,?_⟩
  · intro d h hh p q r ha
    exact sharp_spacing_v74_candidate h hh p q r ha
  · intro d h hh m k
    exact ⟨(collision_norms_v71_candidate h hh m k).1,(collision_norms_v71_candidate h hh m k).2,
      sep_collision_norm_v74_candidate h hh m k⟩
  · intro d h hh f g hf hg
    exact ⟨(hy_nonattainment_v73_candidate h hh f g hf hg).1,mixed_equality_iff_v74_candidate h hh f hf g hg⟩
  · intro d h hh m c g hg
    exact mixed_scalar_atom_equality_v74_candidate h hh m c g hg

/-- The original l1 norm cannot be submultiplicative for either Hartley
product: one common pair of normalized atoms witnesses the failure. -/
theorem original_norm_not_submul_v74_candidate (d : ℕ) (hd : 0 < d) (h : ℝ) (hh : 0 < h) :
    ∃ f g : Seq d, SeqMem h 1 f ∧ SeqMem h 1 g ∧
      seqNorm h 1 f*seqNorm h 1 g < seqNorm h 1 (convH h f g) ∧
      seqNorm h 1 f*seqNorm h 1 g < seqNorm h 1 (convSep h f g) := by
  let m : Lattice d := fun _ => 1
  let k : Lattice d := fun _ => 2
  let i : Fin d := ⟨0,hd⟩
  have hm : m ≠ 0 := by intro E; have J := congrFun E i; norm_num [m] at J
  have hk : k ≠ 0 := by intro E; have J := congrFun E i; norm_num [k] at J
  have hmk : m ≠ -k := by intro E; have J := congrFun E i; norm_num [m,k] at J
  refine ⟨delta h m,delta h k,delta_shift_mem_candidate h hh m,delta_shift_mem_candidate h hh k,?_,?_⟩
  · rw [all_atom_norm_v71_candidate h hh,all_atom_norm_v71_candidate h hh,(collision_norms_v71_candidate h hh m k).1]
    simp [hm,hk,hmk]
  · rw [all_atom_norm_v71_candidate h hh,all_atom_norm_v71_candidate h hh,sep_collision_norm_v74_candidate h hh m k]
    have H : (Finset.univ.filter (fun j : Fin d => m j ≠ 0 ∧ k j ≠ 0 ∧ m j+k j ≠ 0)) = Finset.univ := by
      ext j; simp [m,k]
    rw [H,Finset.card_univ,Fintype.card_fin,one_mul]
    first | exact one_lt_pow₀ (by norm_num : (1:ℝ≥0∞) < 2) (Nat.ne_of_gt hd) | exact?

theorem sharpAllWithDefect_v74_candidate : Targets.SharpAllV74 ∧
    (∀ (d : ℕ) (h : ℝ), 0 < d → 0 < h → ∃ f g : Seq d, SeqMem h 1 f ∧ SeqMem h 1 g ∧
      seqNorm h 1 f*seqNorm h 1 g < seqNorm h 1 (convH h f g) ∧
      seqNorm h 1 f*seqNorm h 1 g < seqNorm h 1 (convSep h f g)) :=
  ⟨sharpAll_v74_candidate,fun d h hd hh => original_norm_not_submul_v74_candidate d hd h hh⟩

end Hartley
