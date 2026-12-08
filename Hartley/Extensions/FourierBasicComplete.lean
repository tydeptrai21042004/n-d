import Hartley.FourierHYExtension

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace Hartley

/-- Reindex one-dimensional lattice sequences by their integer coordinate. -/
def lineLatticeEquiv : ℤ ≃ Lattice 1 where
  toFun k := fun _ => k
  invFun n := n 0
  left_inv _ := rfl
  right_inv n := by funext j; rw [show j=0 from Subsingleton.elim _ _]

/-- Split a lattice into its first coordinate and the remaining coordinates. -/
def latticeConsEquiv (d : ℕ) : ℤ × Lattice d ≃ Lattice (d+1) where
  toFun x := Fin.cons x.1 x.2
  invFun n := (n 0,Fin.tail n)
  left_inv x := by
    apply Prod.ext
    · rfl
    · funext j; rfl
  right_inv n := cons_head_tail_candidate n

/-- Absolute summability and exact product of sums for a finite number of
infinite one-dimensional series. The induction is on dimension, not on a
finite approximation of the lattice. -/
theorem lattice_product_series_candidate (d : ℕ) (F : Fin d → ℤ → ℂ)
    (hF : ∀ j, Summable (fun k => ‖F j k‖)) :
    Summable (fun n : Lattice d => ‖∏ j, F j (n j)‖) ∧
      (∑' n : Lattice d, ∏ j, F j (n j)) = ∏ j, ∑' k, F j k := by
  induction d with
  | zero =>
    letI : Subsingleton (Lattice 0) := ⟨fun x y => funext fun j => Fin.elim0 j⟩
    letI : Finite (Lattice 0) := Finite.of_injective (fun _ : Lattice 0 => ())
      (fun _ _ _ => Subsingleton.elim _ _)
    constructor
    · apply summable_of_ne_finset_zero (s := {(0 : Lattice 0)})
      intro n hn
      exact (hn (Finset.mem_singleton.mpr (Subsingleton.elim n 0))).elim
    · simp [tsum_fintype]
  | succ d ih =>
    let G : Lattice d → ℂ := fun n => ∏ j, F j.succ (n j)
    obtain ⟨hG,EG⟩ := ih (fun j => F j.succ) (fun j => hF j.succ)
    let A : ℤ × Lattice d → ℂ := fun x => F 0 x.1 * G x.2
    have hA := product_norm_summable (F 0) G (hF 0) hG
    have E (x : ℤ × Lattice d) : (∏ j, F j ((latticeConsEquiv d x) j)) = A x := by
      rw [Fin.prod_univ_succ]
      rfl
    constructor
    · apply (latticeConsEquiv d).summable_iff.mp
      change Summable (fun x : ℤ × Lattice d => ‖∏ j, F j ((latticeConsEquiv d x) j)‖)
      simpa only [E, A] using hA
    · calc
        _ = ∑' x : ℤ × Lattice d, A x := by
          rw [← (latticeConsEquiv d).tsum_eq (fun n => ∏ j, F j (n j))]
          exact tsum_congr E
        _ = ∑' k, ∑' n : Lattice d, F 0 k * G n := hA.of_norm.tsum_prod
        _ = _ := by
          simp_rw [tsum_mul_left,tsum_mul_right]
          rw [Fin.prod_univ_succ, ← EG]

/-- Product of nonnegative norm sums is exact (via the same complex
absolutely summable series with real coefficients). -/
theorem lattice_product_norm_sum_candidate (d : ℕ) (F : Fin d → ℤ → ℂ)
    (hF : ∀ j, Summable (fun k => ‖F j k‖)) :
    (∑' n : Lattice d, ‖∏ j, F j (n j)‖) = ∏ j, ∑' k, ‖F j k‖ := by
  have H := (lattice_product_series_candidate d (fun j k => (‖F j k‖ : ℂ)) (by
    intro j; simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hF j)).2
  have J := congrArg Complex.re H
  simp only [← Complex.ofReal_prod,← Complex.ofReal_tsum,Complex.ofReal_re] at J
  simpa only [norm_prod] using J

/-- The tensor of arbitrary absolutely summable factors, without a
finite-support assumption. -/
noncomputable def infiniteTensor {d : ℕ} (f : Fin d → Seq 1) : Seq d :=
  fun n => ∏ j, f j (lineLatticeEquiv (n j))

theorem infiniteTensor_l1_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Fin d → Seq 1) (hf : ∀ j, SeqMem h 1 (f j)) :
    SeqMem h 1 (infiniteTensor f) ∧
      seqNorm h 1 (infiniteTensor f) = ∏ j, seqNorm h 1 (f j) := by
  let F : Fin d → ℤ → ℂ := fun j k => f j (lineLatticeEquiv k)
  have hs (j : Fin d) : Summable (fun k => ‖F j k‖) :=
    lineLatticeEquiv.summable_iff.mpr (seqMem_one_summable h hh _ (hf j))
  have hT : Summable (fun n => ‖infiniteTensor f n‖) := (lattice_product_series_candidate d F hs).1
  have E (j : Fin d) : (∑' k, ‖F j k‖) = ∑' n : Lattice 1, ‖f j n‖ :=
    lineLatticeEquiv.tsum_eq (fun n : Lattice 1 => ‖f j n‖)
  have R : seqNorm h 1 (infiniteTensor f) = ENNReal.ofReal (h^d * ∑' n, ‖infiniteTensor f n‖) := seqNorm_one_real_sum h hh _ hT
  refine ⟨⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩,?_⟩
  · change seqNorm h 1 (infiniteTensor f) < ⊤
    rw [R]
    exact ENNReal.ofReal_lt_top
  · rw [R,show (∑' n, ‖infiniteTensor f n‖) = ∏ j, ∑' k, ‖F j k‖ from lattice_product_norm_sum_candidate d F hs]
    have N (j : Fin d) : seqNorm h 1 (f j) = ENNReal.ofReal (h * ∑' n, ‖f j n‖) := by
      simpa using seqNorm_one_real_sum h hh (f j) (seqMem_one_summable h hh _ (hf j))
    simp_rw [E,N]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => mul_nonneg hh.le (tsum_nonneg (fun n => norm_nonneg (f j n))))]
    congr 1
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Factor the joint Fourier phase over the coordinates. -/
theorem fourier_product_phase_candidate {d : ℕ} (h : ℝ) (n : Lattice d) (y : Frequency d) :
    fourierKernel (phase h n y) = ∏ j, fourierKernel (phase h (lineLatticeEquiv (n j)) (fun _ => y j)) := by
  have E : phase h n y = ∑ j, phase h (lineLatticeEquiv (n j)) (fun _ => y j) := by
    unfold phase lineLatticeEquiv
    simp [Finset.mul_sum]
  rw [E]
  classical
  have H (s : Finset (Fin d)) : fourierKernel (∑ j ∈ s, phase h (lineLatticeEquiv (n j)) (fun _ => y j)) =
      ∏ j ∈ s, fourierKernel (phase h (lineLatticeEquiv (n j)) (fun _ => y j)) := by
    induction s using Finset.induction_on with
    | empty => simp [fourierKernel]
    | @insert j s hj ih => rw [Finset.sum_insert hj,Finset.prod_insert hj,fourierKernel_add,ih]
  exact H Finset.univ

theorem infiniteTensor_fourier_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f : Fin d → Seq 1) (hf : ∀ j, SeqMem h 1 (f j)) (y : Frequency d) :
    fourier h (infiniteTensor f) y = ∏ j, fourier h (f j) (fun _ => y j) := by
  let F : Fin d → ℤ → ℂ := fun j k => f j (lineLatticeEquiv k) * fourierKernel (phase h (lineLatticeEquiv k) (fun _ => y j))
  have hs (j : Fin d) : Summable (fun k => ‖F j k‖) := by
    simp only [F,norm_mul,fourierKernel_norm,mul_one]
    exact lineLatticeEquiv.summable_iff.mpr (seqMem_one_summable h hh _ (hf j))
  unfold fourier
  have T : (fun n : Lattice d => infiniteTensor f n * fourierKernel (phase h n y)) = fun n => ∏ j, F j (n j) := by
    funext n
    rw [infiniteTensor,fourier_product_phase_candidate,← Finset.prod_mul_distrib]
  rw [T]
  change (h:ℂ)^d * (∑' n : Lattice d, ∏ j, F j (n j)) = _
  rw [(lattice_product_series_candidate d F hs).2]
  have E (j : Fin d) : (∑' k, F j k) = ∑' n : Lattice 1, f j n * fourierKernel (phase h n (fun _ => y j)) :=
    lineLatticeEquiv.tsum_eq (fun n : Lattice 1 => f j n * fourierKernel (phase h n (fun _ => y j)))
  simp_rw [E,pow_one,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Global periodicity under integer shifts, so a maximum on a compact
fundamental box is a global maximum. -/
theorem fourier_integer_period_candidate {d : ℕ} (f : Seq d) (y : Frequency d) (k : Lattice d) :
    fourier 1 f (fun j => y j+(k j:ℝ)*(2*Real.pi)) = fourier 1 f y := by
  unfold fourier
  congr 1
  apply tsum_congr
  intro n
  have E : phase 1 n (fun j => y j+(k j:ℝ)*(2*Real.pi)) =
      phase 1 n y + ((∑ j, n j*k j : ℤ):ℝ)*(2*Real.pi) := by
    unfold phase
    simp only [one_mul,mul_add,Finset.sum_add_distrib,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj; ring
  rw [E,fourierKernel_period_shift]

theorem fourier_global_max_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d)
    (hf : SeqMem h 1 f) : ∃ y ∈ box d h, ∀ z, ‖fourier h f z‖ ≤ ‖fourier h f y‖ := by
  have hc := fourier_continuous 1 (by norm_num) f (seqMem_one_summable h hh f hf)
  have hnon : (box d 1).Nonempty := ⟨0, by constructor <;> intro j <;> simp [Real.pi_pos.le]⟩
  obtain ⟨y,hy,hmax⟩ := (isCompact_Icc : IsCompact (box d 1)).exists_isMaxOn hnon hc.norm.continuousOn
  let x : Frequency d := fun j => y j/h
  have hx : x ∈ box d h := by
    constructor <;> intro j
    · exact (div_le_div_iff_of_pos_right hh).2 (by simpa [box] using hy.1 j)
    · exact (div_le_div_iff_of_pos_right hh).2 (by simpa [box] using hy.2 j)
  refine ⟨x,hx,?_⟩
  intro z
  have EX : (fun j => h*x j) = y := by funext j; dsimp [x]; field_simp [hh.ne']
  obtain ⟨w,hw,k,EK⟩ := wrap_unit_box (fun j => h*z j)
  rw [fourier_physical_scale h f z,fourier_physical_scale h f x,EX,EK,fourier_integer_period_candidate,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (hmax hw) (norm_nonneg _)

/-- Physical character orthogonality, with the h^{-d} frequency mass. -/
theorem fourier_orthogonality_physical_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (n m : Lattice d) :
    (∫ y, fourierKernel (-(phase h (n-m) y)) ∂freqMeasure d h) =
      if n=m then (((h:ℂ)^d)⁻¹) else 0 := by
  have T : (fun y => fourierKernel (-(phase h (n-m) y))) = fun y => fourierKernel (phase 1 (-(n-m)) (physicalDilation h y)) := by
    funext y
    rw [← phase_neg_lattice,phase_physical_scale]
    rfl
  have H := integral_physical_dilation h hh
    (fun y : Frequency d => fourierKernel (phase 1 (-(n-m)) y))
    (fourierKernel_continuous.comp (phase_continuous 1 (-(n-m))))
  rw [T, H, freq_character_integral]
  have E : -(n-m)=0 ↔ n=m := by rw [neg_eq_zero,sub_eq_zero]
  by_cases he : n=m
  · rw [if_pos (E.mpr he), if_pos he]
    simp [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  · rw [if_neg (fun hz => he (E.mp hz)), if_neg he, smul_zero]

/-- All three printed Fourier-basic clauses, including the global maximum,
full infinite tensor separation, physical orthogonality and complete basis. -/
def Targets.FourierBasicAll : Prop := Targets.FourierBasic ∧
  ∀ (d : ℕ) (h : ℝ) (hh : 0 < h),
    (∀ f : Seq d, SeqMem h 1 f →
      (∀ y : Frequency d, Summable (fun n => ‖f n * fourierKernel (phase h n y)‖)) ∧
      (∀ y : Frequency d, ∀ j : Fin d, fourier h f (y+periodShift h j)=fourier h f y) ∧
      (∃ y ∈ box d h, ∀ z, ‖fourier h f z‖ ≤ ‖fourier h f y‖)) ∧
    (∀ f : Fin d → Seq 1, (∀ j, SeqMem h 1 (f j)) →
      SeqMem h 1 (infiniteTensor f) ∧ seqNorm h 1 (infiniteTensor f)=∏ j, seqNorm h 1 (f j) ∧
      ∀ y, fourier h (infiniteTensor f) y=∏ j, fourier h (f j) (fun _ => y j)) ∧
    (∀ n m : Lattice d, (∫ y, fourierKernel (-(phase h (n-m) y)) ∂freqMeasure d h) =
      if n=m then (((h:ℂ)^d)⁻¹) else 0) ∧
    (∃ B : HilbertBasis (Lattice d) ℂ (PhysicalL2 d h), ∀ n,
      B n = physicalKernelVector .fourier h hh n)

theorem FourierBasicAll_candidate : Targets.FourierBasicAll := by
  refine ⟨fourierBasic_candidate,?_⟩
  intro d h hh
  refine ⟨?_,?_,fourier_orthogonality_physical_candidate h hh,
    ⟨completePhysicalBasis .fourier h hh,completePhysicalBasis_apply_candidate .fourier h hh⟩⟩
  · intro f hf
    exact ⟨fourier_absolute h f (seqMem_one_summable h hh f hf),
      fourier_periodic_coordinate h hh f,fourier_global_max_candidate h hh f hf⟩
  · intro f hf
    exact ⟨(infiniteTensor_l1_candidate h hh f hf).1,(infiniteTensor_l1_candidate h hh f hf).2,
      infiniteTensor_fourier_candidate h hh f hf⟩

example : Targets.FourierBasicAll := FourierBasicAll_candidate
end Hartley
