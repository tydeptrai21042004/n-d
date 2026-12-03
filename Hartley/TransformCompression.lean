import Hartley.MeasureYoung
import Hartley.YoungSharp
import Hartley.AnalyticReduction

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology
namespace Hartley

/-- The finite pushforward into the *actual* one-dimensional sequence type. -/
noncomputable def transformPush {d e : ℕ} (E : Lattice d → Lattice e)
    (f : FinSeq d) : FinSeq e :=
  ((supportedOfFinsupp f).push E).toFinsupp

theorem transformPush_apply {d e : ℕ} (E : Lattice d → Lattice e)
    (f : FinSeq d) (k : Lattice e) :
    transformPush E f k = atomicPush f.support E f k := by
  exact supported_toFinsupp_apply ((supportedOfFinsupp f).push E) k

theorem transformPush_nonzero {d e : ℕ} (E : Lattice d → Lattice e)
    (f : FinSeq d) (hf : f ≠ 0) (hE : Set.InjOn E (↑f.support : Set (Lattice d))) :
    transformPush E f ≠ 0 := by
  classical
  intro hzero
  apply hf
  ext x
  by_cases hx : x ∈ f.support
  · have H := transformPush_apply E f (E x)
    rw [atomicPush_at_injective f.support E f hE x hx, hzero] at H
    simpa using H.symm
  · simpa [Finsupp.mem_support_iff] using hx

theorem transformPush_norm {d e : ℕ} (E : Lattice d → Lattice e)
    (f : FinSeq d) (p : ℝ≥0∞) (hp : p ≠ 0)
    (hE : Set.InjOn E (↑f.support : Set (Lattice d))) :
    seqNorm 1 p (transformPush E f) = seqNorm 1 p f := by
  rw [seqNorm_one_count, seqNorm_one_count]
  have H : (transformPush E f : Seq e) = atomicPush f.support E f := by
    funext k; exact transformPush_apply E f k
  rw [H]
  exact atomic_count_norm f.support E f p hp hE (fun x hx => by
    simpa [Finsupp.mem_support_iff] using hx)

/-- Reindex the actual Hartley series using a finite injective map that
intertwines the phase. The support need not be assumed to be a box. -/
theorem transformPush_joint {d e : ℕ} (E : Lattice d → Lattice e)
    (f : FinSeq d) (hE : Set.InjOn E (↑f.support : Set (Lattice d)))
    (y : Frequency d) (z : Frequency e)
    (hphase : ∀ n ∈ f.support, phase 1 (E n) z = phase 1 n y) :
    jointHartley 1 (transformPush E f) z = jointHartley 1 f y := by
  classical
  rw [joint_finsupp_partial 1 f y]
  unfold jointHartley jointPartial
  simp only [Complex.ofReal_one, one_pow, one_mul]
  rw [tsum_eq_sum (s := f.support.image E)]
  · rw [Finset.sum_image (fun x hx x' hx' H => hE hx hx' H)]
    apply Finset.sum_congr rfl
    intro x hx
    rw [transformPush_apply, atomicPush_at_injective f.support E f hE x hx, hphase x hx]
  · intro k hk
    rw [transformPush_apply, atomicPush_off_image f.support E f k
      (fun x hx H => hk (Finset.mem_image.mpr ⟨x,hx,H⟩)), zero_mul]

/-- The manuscript integer encoding expressed in the lattice of dimension one. -/
def encodeOne {d : ℕ} (N : ℤ) (n : Lattice d) : Lattice 1 := fun _ => encode N n

theorem encodeOne_eventually_injective {d : ℕ} (s : Finset (Lattice d)) :
    ∃ B : ℕ, ∀ N ≥ B, Set.InjOn (encodeOne (N : ℤ)) (↑s : Set (Lattice d)) := by
  obtain ⟨B,hB⟩ := eventual_injection d s
  refine ⟨B, fun N hN x hx y hy H => hB N hN hx hy ?_⟩
  exact congrFun H (0 : Fin 1)

theorem encodeOne_phase {d : ℕ} (N : ℤ) (n : Lattice d) (t : ℝ) :
    phase 1 (encodeOne N n) (fun _ => t) = phase 1 n (curve N t) := by
  rw [phase_curve]
  simp [phase,encodeOne,Fin.sum_univ_one]

/-- Both exact sequence-norm preservation and actual polynomial restriction
for every sufficiently large integer base. This discharges the algebraic
clauses of lem:compression, without assuming the integral convergence clause. -/
theorem compression_finsupp_actual {d : ℕ} (f : FinSeq d) (hf : f ≠ 0) :
    ∃ B : ℕ, ∀ N ≥ B,
      transformPush (encodeOne (N : ℤ)) f ≠ 0 ∧
      (∀ p : ℝ≥0∞, p ≠ 0 →
        seqNorm 1 p (transformPush (encodeOne (N : ℤ)) f) = seqNorm 1 p f) ∧
      (∀ t : ℝ, jointHartley 1 (transformPush (encodeOne (N : ℤ)) f) (fun _ => t) =
        jointHartley 1 f (curve (N : ℤ) t)) := by
  obtain ⟨B,hB⟩ := encodeOne_eventually_injective f.support
  refine ⟨B, fun N hN => ⟨transformPush_nonzero _ f hf (hB N hN), ?_, ?_⟩⟩
  · intro p hp
    exact transformPush_norm _ f p hp (hB N hN)
  · intro t
    exact transformPush_joint _ f (hB N hN) _ _ (fun n _ => encodeOne_phase _ n t)

/-- The reverse embedding uses the first coordinate of a genuine 1D lattice. -/
def axisOne (d : ℕ) (n : Lattice 1) : Lattice (d+1) := axisEmbed d (n 0)

theorem axisOne_injective (d : ℕ) : Function.Injective (axisOne d) := by
  intro n m H
  have E := axisEmbed_injective d H
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  simpa only [hj] using E

theorem axisOne_phase (d : ℕ) (n : Lattice 1) (y : Frequency (d+1)) :
    phase 1 (axisOne d n) y = phase 1 n (fun _ => y 0) := by
  classical
  simp only [phase,one_mul,Fin.sum_univ_one]
  rw [Finset.sum_eq_single (0 : Fin (d+1))]
  · simp [axisOne,axisEmbed]
  · intro j hj hne; simp [axisOne,axisEmbed,hne]
  · simp

theorem axisOne_joint_actual (d : ℕ) (f : FinSeq 1) (y : Frequency (d+1)) :
    jointHartley 1 (transformPush (axisOne d) f) y = jointHartley 1 f (fun _ => y 0) := by
  exact transformPush_joint (axisOne d) f (axisOne_injective d).injOn _ _
    (fun n _ => (axisOne_phase d n y).symm)

/-- General supremum transfer when a target witness is a limit of source
witnesses. In contrast to exact finite ratio transfer, this is suitable for
Hausdorff–Young compression where the frequency norm is only asymptotic. -/
theorem ennreal_sup_limit_transfer {X Y : Type*} (R : X → ℝ≥0∞) (S : Y → ℝ≥0∞)
    (h : ∀ x, ∃ u : ℕ → ℝ≥0∞, Tendsto u atTop (𝓝 (R x)) ∧
      ∀ᶠ n in atTop, ∃ y, u n = S y) : (⨆ x, R x) ≤ ⨆ y, S y := by
  apply iSup_le
  intro x
  obtain ⟨u,hu,hv⟩ := h x
  apply le_of_tendsto hu
  filter_upwards [hv] with n hn
  obtain ⟨y,hy⟩ := hn
  rw [hy]
  exact le_iSup S y

/-- Closing the joint constant at h=1 reduces to the two remaining frequency
norm bridges, written here for the original C definition. These hypotheses
are not supplied by this theorem and must be proved separately. -/
theorem joint_constant_from_ratio_bridges (d : ℕ) (p : ℝ≥0∞)
    (hforward : ∀ f : {f : FinSeq (d+1) // f ≠ 0},
      ∃ u : ℕ → ℝ≥0∞,
        Tendsto u atTop (𝓝 (freqNorm 1 (Targets.conjExp p) (jointHartley 1 f.val) /
          seqNorm 1 p f.val)) ∧
        ∀ᶠ n in atTop, ∃ g : {g : FinSeq 1 // g ≠ 0},
          u n = freqNorm 1 (Targets.conjExp p) (jointHartley 1 g.val) / seqNorm 1 p g.val)
    (hbackward : ∀ f : {f : FinSeq 1 // f ≠ 0},
      ∃ g : {g : FinSeq (d+1) // g ≠ 0},
        freqNorm 1 (Targets.conjExp p) (jointHartley 1 f.val) / seqNorm 1 p f.val =
        freqNorm 1 (Targets.conjExp p) (jointHartley 1 g.val) / seqNorm 1 p g.val) :
    Targets.C (@jointHartley (d+1)) 1 p = Targets.C (@jointHartley 1) 1 p := by
  unfold Targets.C
  exact le_antisymm (ennreal_sup_limit_transfer _ _ hforward)
    (ratio_sup_transfer _ _ hbackward)

/-- Forward inequality on the original C at h=1. Only the frequency norm
convergence is a hypothesis; nonzero witnesses, norm preservation, and
cancellation of the denominator are discharged by the earlier lemmas. -/
theorem joint_constant_unit_forward (d : ℕ) (p : ℝ≥0∞) (hp : p ≠ 0)
    (hlim : ∀ f : FinSeq (d+1), f ≠ 0 →
      Tendsto (fun N : ℕ => freqNorm 1 (Targets.conjExp p)
        (jointHartley 1 (transformPush (encodeOne (N : ℤ)) f))) atTop
        (𝓝 (freqNorm 1 (Targets.conjExp p) (jointHartley 1 f)))) :
    Targets.C (@jointHartley (d+1)) 1 p ≤ Targets.C (@jointHartley 1) 1 p := by
  unfold Targets.C
  apply iSup_le
  intro f
  have hf : (f.val : Seq (d+1)) ≠ 0 := by
    intro H; apply f.property; ext x; exact congrFun H x
  have h0 := seqNorm_ne_zero_of_ne_zero 1 (by norm_num) p hp _ hf
  have ht := (finsupp_seqMem 1 (by norm_num) p hp f.val).2.ne
  apply (ENNReal.div_le_iff h0 ht).2
  apply le_of_tendsto (hlim f.val f.property)
  obtain ⟨B,hB⟩ := compression_finsupp_actual f.val f.property
  filter_upwards [eventually_ge_atTop B] with N hN
  obtain ⟨hn,he,_⟩ := hB N hN
  let g : {g : FinSeq 1 // g ≠ 0} := ⟨transformPush (encodeOne (N : ℤ)) f.val,hn⟩
  have H := le_iSup (fun g : {g : FinSeq 1 // g ≠ 0} =>
    freqNorm 1 (Targets.conjExp p) (jointHartley 1 g.val) / seqNorm 1 p g.val) g
  change freqNorm 1 (Targets.conjExp p) (jointHartley 1 (transformPush (encodeOne (N : ℤ)) f.val)) /
    seqNorm 1 p (transformPush (encodeOne (N : ℤ)) f.val) ≤ _ at H
  rw [he p hp] at H
  exact (ENNReal.div_le_iff h0 ht).1 H

/-- Reverse inequality on the actual C at h=1, assuming only that the
probability frequency norm is preserved under the first-coordinate embedding. -/
theorem joint_constant_unit_backward (d : ℕ) (p : ℝ≥0∞) (hp : p ≠ 0)
    (hfreq : ∀ f : FinSeq 1,
      freqNorm 1 (Targets.conjExp p) (jointHartley 1 (transformPush (axisOne d) f)) =
      freqNorm 1 (Targets.conjExp p) (jointHartley 1 f)) :
    Targets.C (@jointHartley 1) 1 p ≤ Targets.C (@jointHartley (d+1)) 1 p := by
  unfold Targets.C
  apply iSup_le
  intro f
  let g : {g : FinSeq (d+1) // g ≠ 0} :=
    ⟨transformPush (axisOne d) f.val,transformPush_nonzero _ f.val f.property (axisOne_injective d).injOn⟩
  have H := le_iSup (fun g : {g : FinSeq (d+1) // g ≠ 0} =>
    freqNorm 1 (Targets.conjExp p) (jointHartley 1 g.val) / seqNorm 1 p g.val) g
  change freqNorm 1 (Targets.conjExp p) (jointHartley 1 (transformPush (axisOne d) f.val)) /
    seqNorm 1 p (transformPush (axisOne d) f.val) ≤ _ at H
  rw [hfreq f.val,transformPush_norm _ f.val p hp (axisOne_injective d).injOn] at H
  exact H

end Hartley
