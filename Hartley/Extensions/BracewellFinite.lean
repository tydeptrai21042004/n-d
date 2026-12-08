import Hartley.Extensions.ConversionComplete
import Hartley.AbsoluteAlgebra

open scoped ENNReal BigOperators
open MeasureTheory
namespace Hartley

noncomputable def oddSeq {d : ℕ} (f : Seq d) : Seq d := fun n => (f n - f (-n))/2

theorem joint_reflect_candidate {d : ℕ} (h : ℝ) (f : Seq d) (y : Frequency d) :
    jointHartley h (reflect f) y = jointHartley h f (-y) := by
  unfold jointHartley reflect
  congr 1
  rw [← (Equiv.neg (Lattice d)).tsum_eq]
  apply tsum_congr
  intro n
  simp only [Equiv.neg_apply,neg_neg,phase_neg_lattice,phase_neg_frequency]

theorem odd_mem_one_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) (hf : SeqMem h 1 f) :
    SeqMem h 1 (oddSeq f) := by
  have hr := seqMem_reflect h hh 1 one_ne_zero f hf
  have E : oddSeq f = (1/2:ℂ) • (f-reflect f) := by
    funext n; simp [oddSeq,reflect,smul_eq_mul]; ring
  rw [E]
  exact (hf.sub hr).const_smul _

theorem joint_odd_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) (hf : SeqMem h 1 f)
    (y : Frequency d) : jointHartley h (oddSeq f) y = (jointHartley h f y-jointHartley h f (-y))/2 := by
  have hs := seqMem_one_summable h hh f hf
  have hr := seqMem_one_summable h hh (reflect f) (seqMem_reflect h hh 1 one_ne_zero f hf)
  rw [← joint_reflect_candidate h f y]
  unfold jointHartley oddSeq reflect
  have E : (fun n : Lattice d => ((f n-f (-n))/2)*(cas (phase h n y):ℂ)) =
      fun n => (1/2:ℂ)*(f n*(cas (phase h n y):ℂ)-f (-n)*(cas (phase h n y):ℂ)) := by
    funext n; ring
  have h₁ : Summable (fun n : Lattice d => f n * (cas (phase h n y) : ℂ)) :=
    (joint_absolute h f hs y).of_norm
  have h₂ : Summable (fun n : Lattice d => f (-n) * (cas (phase h n y) : ℂ)) := by
    simpa only [reflect] using (joint_absolute h (reflect f) hr y).of_norm
  rw [E, tsum_mul_left, h₁.tsum_sub h₂]
  ring

theorem odd_zero_iff_candidate {d : ℕ} (f : Seq d) : oddSeq f = 0 ↔ reflect f = f := by
  constructor
  · intro H; funext n; have J := congrFun H n; change (f n-f (-n))/2=0 at J
    change f (-n)=f n; linear_combination -2*J
  · intro H; funext n; simp [oddSeq,show f (-n)=f n from congrFun H n]

noncomputable def oddFinite {d : ℕ} (f : FinSeq d) : FinSeq d := by
  classical
  exact cut (f.support ∪ f.support.image Neg.neg) (oddSeq f)

theorem oddFinite_apply_candidate {d : ℕ} (f : FinSeq d) : (oddFinite f : Seq d) = oddSeq f := by
  classical
  funext n
  unfold oddFinite
  rw [cut_apply]
  split_ifs with hn
  · rfl
  · have H : n ∉ f.support := fun h => hn (Finset.mem_union_left _ h)
    have J : -n ∉ f.support := fun h => hn (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-n,h,neg_neg n⟩))
    simp [oddSeq,Finsupp.notMem_support_iff.mp H,Finsupp.notMem_support_iff.mp J]

/-- Finite convolution has no zero divisors. Use injective integer encoding
of the supports and the unique maximal encoded index in each support. -/
theorem finite_convolution_no_zero_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f g : FinSeq d) (hf : f ≠ 0) (hg : g ≠ 0) : convF h f g ≠ 0 := by
  classical
  obtain ⟨B,hB⟩ := eventual_injection d (f.support ∪ g.support)
  let E : Lattice d → ℤ := encode (d := d) (B : ℤ)
  have hE := hB B le_rfl
  have hfS : f.support.Nonempty := by
    by_contra H; apply hf; ext n
    exact Finsupp.notMem_support_iff.mp (fun hn => H ⟨n,hn⟩)
  have hgS : g.support.Nonempty := by
    by_contra H; apply hg; ext n
    exact Finsupp.notMem_support_iff.mp (fun hn => H ⟨n,hn⟩)
  let A := f.support.image E
  let C := g.support.image E
  have hA : A.Nonempty := hfS.image _
  have hC : C.Nonempty := hgS.image _
  obtain ⟨x,hx,hxmax⟩ := Finset.mem_image.mp (Finset.max'_mem A hA)
  obtain ⟨y,hy,hymax⟩ := Finset.mem_image.mp (Finset.max'_mem C hC)
  have hxle (m : Lattice d) (hm : m ∈ f.support) : E m ≤ E x := by
    rw [hxmax]; exact Finset.le_max' A _ (Finset.mem_image.mpr ⟨m,hm,rfl⟩)
  have hyle (m : Lattice d) (hm : m ∈ g.support) : E m ≤ E y := by
    rw [hymax]; exact Finset.le_max' C _ (Finset.mem_image.mpr ⟨m,hm,rfl⟩)
  have unique (m : Lattice d) (hm : m ∈ f.support) (hz : x+y-m ∈ g.support) : m=x := by
    have J : E m + E (x+y-m) = E x + E y := by
      change encode (B:ℤ) m + encode (B:ℤ) (x+y-m) = _
      rw [← encode_add,show m+(x+y-m)=x+y by abel,encode_add]
    have H : E m = E x := by linarith [hxle m hm,hyle _ hz]
    exact hE (Finset.mem_union_left _ hm) (Finset.mem_union_left _ hx) H
  have V : convF h f g (x+y) = (h:ℂ)^d * (f x*g y) := by
    unfold convF
    congr 1
    rw [tsum_eq_single x]
    · rw [show x+y-x=y by abel]
    · intro m hm
      by_cases hs : m ∈ f.support
      · have J : x+y-m ∉ g.support := fun hz => hm (unique m hs hz)
        simp [Finsupp.notMem_support_iff.mp J]
      · simp [Finsupp.notMem_support_iff.mp hs]
  intro hz
  have Z := congrFun hz (x+y)
  rw [V] at Z
  have hhn : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  exact (mul_ne_zero (pow_ne_zero _ hhn) (mul_ne_zero (Finsupp.mem_support_iff.mp hx) (Finsupp.mem_support_iff.mp hy))) (by simpa using Z)

/-- A product of two finite-support Hartley transforms can vanish identically
only when one of the original finite sequences vanishes. -/
theorem finite_hartley_product_zero_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f g : FinSeq d) (H : ∀ y, jointHartley h f y * jointHartley h g y = 0) : f = 0 ∨ g = 0 := by
  classical
  by_contra hn
  push_neg at hn
  let u := mixFinsuppCandidate Neg.neg neg_neg f
  let v := mixFinsuppCandidate Neg.neg neg_neg g
  have hu : (u : Seq d) = phi f := mixFinsupp_apply_candidate Neg.neg neg_neg f
  have hv : (v : Seq d) = phi g := mixFinsupp_apply_candidate Neg.neg neg_neg g
  have h1 := finsupp_seqMem h hh 1 one_ne_zero f
  have h2 := finsupp_seqMem h hh 1 one_ne_zero g
  have U : u ≠ 0 := by
    intro hz; apply hn.1; ext n
    have K : phi (f : Seq d) = 0 := hu.symm.trans (by rw [hz]; rfl)
    have L := congrArg phiInv K
    rw [phi_inverse] at L
    simpa [phiInv,unmix] using congrFun L n
  have W : v ≠ 0 := by
    intro hz; apply hn.2; ext n
    have K : phi (g : Seq d) = 0 := hv.symm.trans (by rw [hz]; rfl)
    have L := congrArg phiInv K
    rw [phi_inverse] at L
    simpa [phiInv,unmix] using congrFun L n
  have u1 := finsupp_seqMem h hh 1 one_ne_zero u
  have v1 := finsupp_seqMem h hh 1 one_ne_zero v
  have Z : fourier h (convF h u v) = fourier h (0 : Seq d) := by
    funext y
    rw [fourier_convolution_factorization h hh _ _ u1 v1,hu,hv,
      ← joint_operator_weighted_l1 h hh f h1,← joint_operator_weighted_l1 h hh g h2,H y]
    simp [fourier]
  exact finite_convolution_no_zero_candidate h hh u v U W
    (fourier_absolute_injective_candidate h hh _ _ (convF_mem_one h hh _ _ u1 v1) (by exact MemLp.zero) Z)

theorem bracewell_odd_defect_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : Seq d)
    (hf : SeqMem h 1 f) (hg : SeqMem h 1 g) (y : Frequency d) :
    jointHartley h (convF h f g) y - jointHartley h f y * jointHartley h g y =
      -2 * jointHartley h (oddSeq f) y * jointHartley h (oddSeq g) y := by
  rw [bracewellFormula_candidate d h f g hh hf hg y,bracewell_defect,
    joint_odd_candidate h hh f hf,joint_odd_candidate h hh g hg]

theorem bracewell_finite_even_iff_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f g : FinSeq d) :
    (∀ y, jointHartley h (convF h f g) y = jointHartley h f y * jointHartley h g y) ↔
      reflect (f : Seq d) = f ∨ reflect (g : Seq d) = g := by
  have hf := finsupp_seqMem h hh 1 one_ne_zero f
  have hg := finsupp_seqMem h hh 1 one_ne_zero g
  constructor
  · intro H
    have Z (y : Frequency d) : jointHartley h (oddFinite f) y * jointHartley h (oddFinite g) y = 0 := by
      have J := bracewell_odd_defect_candidate h hh f g hf hg y
      rw [H y,sub_self,← oddFinite_apply_candidate f,← oddFinite_apply_candidate g] at J
      have K : (-2 : ℂ) * (jointHartley h (oddFinite f) y *
          jointHartley h (oddFinite g) y) = 0 := by
        simpa only [mul_assoc] using J.symm
      exact (mul_eq_zero.mp K).resolve_left (by norm_num)
    rcases finite_hartley_product_zero_candidate h hh (oddFinite f) (oddFinite g) Z with J | J
    · left; apply (odd_zero_iff_candidate f).mp
      rw [← oddFinite_apply_candidate,J]; rfl
    · right; apply (odd_zero_iff_candidate g).mp
      rw [← oddFinite_apply_candidate,J]; rfl
  · intro H y
    have J := bracewell_odd_defect_candidate h hh f g hf hg y
    rcases H with E | E
    · rw [(odd_zero_iff_candidate f).mpr E] at J
      have K : jointHartley h (0 : Seq d) y = 0 := by simp [jointHartley]
      rw [K] at J
      simpa [sub_eq_zero] using J
    · rw [(odd_zero_iff_candidate g).mpr E] at J
      have K : jointHartley h (0 : Seq d) y = 0 := by simp [jointHartley]
      rw [K] at J
      simpa [sub_eq_zero] using J

/-- The normalized point masses multiply by lattice addition under Fourier convolution. -/
theorem convF_delta_pair_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (m n : Lattice d) :
    convF h (delta h m) (delta h n) = delta h (m+n) := by
  funext z
  have hz : (h : ℂ)^d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hh.ne')
  unfold convF
  rw [tsum_eq_single m]
  · rw [delta,if_pos rfl]
    by_cases E : z=m+n
    · subst z
      rw [show m+n-m=n by abel,delta,if_pos rfl,delta,if_pos rfl]
      field_simp [hz]
    · have J : z-m ≠ n := fun K => E (by rw [← K]; abel)
      simp [delta,J,E]
  · intro k hk; simp [delta,hk]

theorem joint_delta_pair_kernel_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (m : Lattice d) (y : Frequency d) :
    jointHartley h (delta h m) y = (cas (phase h m y) : ℂ) := by
  unfold jointHartley
  rw [tsum_eq_single m]
  · simp only [delta, eq_self, if_true, ← mul_assoc]
    have hz : (h : ℂ)^d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hh.ne')
    rw [mul_inv_cancel₀ hz, one_mul]
  · intro n hn; simp [delta,hn]

theorem bracewell_delta_counterexample_candidate (d : ℕ) (h : ℝ) (hh : 0 < h) :
    let m : Lattice (d+1) := Fin.cons 1 (fun _ : Fin d => 0)
    let y : Frequency (d+1) := Fin.cons (Real.pi/(2*h)) (fun _ : Fin d => 0)
    jointHartley h (convF h (delta h m) (delta h m)) y = -1 ∧ jointHartley h (delta h m) y ^ 2 = 1 := by
  dsimp only
  let m : Lattice (d+1) := Fin.cons 1 (fun _ : Fin d => 0)
  let y : Frequency (d+1) := Fin.cons (Real.pi/(2*h)) (fun _ : Fin d => 0)
  have P : phase h m y = Real.pi/2 := by
    simp [phase,m,y,Fin.sum_univ_succ]
    field_simp [hh.ne']
  have Q : phase h (m+m) y = Real.pi := by rw [phase_add_lattice,P]; ring
  change jointHartley h (convF h (delta h m) (delta h m)) y = -1 ∧ jointHartley h (delta h m) y ^ 2 = 1
  rw [convF_delta_pair_candidate h hh, joint_delta_pair_kernel_candidate h hh, joint_delta_pair_kernel_candidate h hh,P,Q]
  simp [cas,Real.cos_pi_div_two,Real.sin_pi_div_two]

/-- The actual full l1 product identity and its odd-part defect, plus the
finite-support iff converse. The l2 × l1 extension is tracked separately. -/
def Targets.BracewellFiniteAll : Prop := Targets.BracewellFormula ∧
    (∀ (d : ℕ) (h : ℝ), 0 < h → ∀ f g : Seq d, SeqMem h 1 f → SeqMem h 1 g → ∀ y,
      jointHartley h (convF h f g) y = ((jointHartley h f y+jointHartley h f (-y))/2)*jointHartley h g y +
        ((jointHartley h f y-jointHartley h f (-y))/2)*jointHartley h g (-y) ∧
      jointHartley h (oddSeq f) y = (jointHartley h f y-jointHartley h f (-y))/2 ∧
      jointHartley h (oddSeq g) y = (jointHartley h g y-jointHartley h g (-y))/2 ∧
      jointHartley h (convF h f g) y-jointHartley h f y*jointHartley h g y =
        -2*jointHartley h (oddSeq f) y*jointHartley h (oddSeq g) y) ∧
    (∀ (d : ℕ) (h : ℝ), 0 < h → ∀ f g : FinSeq d,
      (∀ y, jointHartley h (convF h f g) y=jointHartley h f y*jointHartley h g y) ↔
        reflect (f:Seq d)=f ∨ reflect (g:Seq d)=g) ∧
    (∀ (d : ℕ) (h : ℝ), 0 < h →
      let m : Lattice (d+1) := Fin.cons 1 (fun _ : Fin d => 0)
      let y : Frequency (d+1) := Fin.cons (Real.pi/(2*h)) (fun _ : Fin d => 0)
      jointHartley h (convF h (delta h m) (delta h m)) y = -1 ∧ jointHartley h (delta h m) y ^ 2 = 1)

theorem bracewellFiniteAll_candidate : Targets.BracewellFiniteAll := by
  refine ⟨bracewellFormula_candidate,?_,fun _ => bracewell_finite_even_iff_candidate,bracewell_delta_counterexample_candidate⟩
  intro d h hh f g hf hg y
  refine ⟨?_,joint_odd_candidate h hh f hf y,joint_odd_candidate h hh g hg y,bracewell_odd_defect_candidate h hh f g hf hg y⟩
  rw [bracewellFormula_candidate d h f g hh hf hg y]
  unfold bracewell; ring

example : Targets.BracewellFiniteAll := bracewellFiniteAll_candidate
end Hartley
