import Hartley.Extensions.SeparableCollisionV74
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Hartley

/-- A nonzero lattice character cannot equal a fixed complex number on a set
of positive measure. The preimage, if nonempty, lies in countably many affine
phase hyperplanes. -/
theorem character_level_ae_v74_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (n : Lattice d) (hn : n ≠ 0) (z : ℂ) :
    ∀ᵐ y ∂freqMeasure d h, fourierKernel (phase h n y) ≠ z := by
  by_cases H : ∃ y : Frequency d, fourierKernel (phase h n y) = z
  · obtain ⟨y₀,hy₀⟩ := H
    have N (k : ℤ) : ∀ᵐ y ∂freqMeasure d h,
        phase h n y ≠ phase h n y₀ + (k:ℝ)*Real.pi := by
      rw [ae_iff]
      simp only [not_not]
      have E := phase_level_null_v73_candidate h hh n hn (phase h n y₀+(k:ℝ)*Real.pi)
      unfold freqMeasure
      rw [Measure.smul_apply,Measure.restrict_apply]
      · rw [measure_mono_null Set.inter_subset_left E,smul_eq_mul,mul_zero]
      · exact (isClosed_singleton.preimage (phase_continuous h n)).measurableSet
    filter_upwards [ae_all_iff.mpr N] with y hy
    intro E
    have P : fourierKernel (phase h n y - phase h n y₀) = 1 := by
      rw [sub_eq_add_neg,fourierKernel_add,E,← hy₀,← fourierKernel_add,add_neg_cancel]
      simp [fourierKernel]
    have Q := congrArg Complex.im P
    have hs : Real.sin (phase h n y - phase h n y₀) = 0 := by
      have Q' : Real.sin (phase h n y₀ - phase h n y) = 0 := by
        simpa [fourierKernel,Complex.exp_im,Complex.mul_im,Complex.mul_re,Real.sin_neg] using Q
      rw [show phase h n y₀ - phase h n y = -(phase h n y - phase h n y₀) by ring,
        Real.sin_neg,neg_eq_zero] at Q'
      exact Q'
    obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hs
    exact hy k (by linarith)
  · exact Eventually.of_forall (fun y hy => H ⟨y,hy⟩)

/-- Strict triangle inequality when the two nonzero vectors are not on the
same oriented ray. Proof uses a positive squared distance of scaled vectors. -/
theorem complex_scaled_triangle_v74_candidate (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : (‖v‖:ℂ)*u ≠ (‖u‖:ℂ)*v) : ‖u+v‖ < ‖u‖+‖v‖ := by
  have A : ‖u‖^2 = u.re^2+u.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; ring
  have B : ‖v‖^2 = v.re^2+v.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; ring
  have D : ‖(‖v‖:ℂ)*u-(‖u‖:ℂ)*v‖^2 =
      2*‖u‖*‖v‖*(‖u‖*‖v‖-(u.re*v.re+u.im*v.im)) := by
    calc
      _ = ‖v‖^2*(u.re^2+u.im^2)+‖u‖^2*(v.re^2+v.im^2)-
          2*‖u‖*‖v‖*(u.re*v.re+u.im*v.im) := by
        rw [Complex.sq_norm,Complex.normSq_apply]
        simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
        ring
      _ = _ := by rw [← A,← B]; ring
  have hpos : 0 < ‖(‖v‖:ℂ)*u-(‖u‖:ℂ)*v‖^2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  rw [D] at hpos
  have hp : 0 < 2*‖u‖*‖v‖ := mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hu)) (norm_pos_iff.mpr hv)
  have he : 0 < ‖u‖*‖v‖-(u.re*v.re+u.im*v.im) := by
    by_contra! H
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hp.le H)) hpos
  exact complex_triangle_strict_v58_candidate u v (sub_pos.mp he)

/-- Two different nonzero Fourier coefficients have different normalized
phases at almost every physical frequency. -/
theorem distinct_fourier_terms_ae_v74_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (m n : Lattice d) (hmn : m ≠ n) (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∀ᵐ y ∂freqMeasure d h,
      (‖b‖:ℂ)*(a*fourierKernel (phase h m y)) ≠
        (‖a‖:ℂ)*(b*fourierKernel (phase h n y)) := by
  let A : ℂ := (‖b‖:ℂ)*a
  let B : ℂ := (‖a‖:ℂ)*b
  have hA : A ≠ 0 := mul_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hb) ha
  filter_upwards [character_level_ae_v74_candidate h hh (m-n) (sub_ne_zero.mpr hmn) (B/A)] with y hy
  intro E
  have H : A * fourierKernel (phase h m y) = B * fourierKernel (phase h n y) := by
    simpa [A,B,mul_assoc] using E
  have Q := congrArg (fun z : ℂ => z * fourierKernel (-(phase h n y))) H
  have P : phase h (m-n) y = phase h m y - phase h n y := by
    rw [sub_eq_add_neg,phase_add_lattice,phase_neg_lattice,sub_eq_add_neg]
  have R : A * fourierKernel (phase h (m-n) y) = B := by
    rw [P,sub_eq_add_neg,fourierKernel_add]
    simpa only [mul_assoc,← fourierKernel_add,add_neg_cancel,show fourierKernel 0 = 1 by simp [fourierKernel],mul_one] using Q
  apply hy
  apply (eq_div_iff hA).mpr
  simpa [mul_comm] using R

/-- The strict Fourier bound for any finite sequence with at least two
nonzero coefficients. This is the necessary mixed equality ingredient. -/
theorem fourier_two_support_ae_strict_v74_candidate {d : ℕ} (f : FinSeq d)
    (m n : Lattice d) (hm : m ∈ f.support) (hn : n ∈ f.support) (hmn : m ≠ n) :
    ∀ᵐ y ∂freqMeasure d 1, ‖fourier 1 f y‖ < ∑ k ∈ f.support, ‖f k‖ := by
  classical
  have hm0 := Finsupp.mem_support_iff.mp hm
  have hn0 := Finsupp.mem_support_iff.mp hn
  filter_upwards [distinct_fourier_terms_ae_v74_candidate 1 (by norm_num) m n hmn (f m) (f n) hm0 hn0] with y hy
  let z := fun k => f k * fourierKernel (phase 1 k y)
  have Nz (k : Lattice d) : ‖z k‖ = ‖f k‖ := by simp [z,fourierKernel_norm]
  have zm : z m ≠ 0 := by intro E; have H := Nz m; rw [E,norm_zero] at H; exact hm0 (norm_eq_zero.mp H.symm)
  have zn : z n ≠ 0 := by intro E; have H := Nz n; rw [E,norm_zero] at H; exact hn0 (norm_eq_zero.mp H.symm)
  have hne : (‖z n‖:ℂ)*z m ≠ (‖z m‖:ℂ)*z n := by
    rw [Nz n,Nz m]
    exact hy
  have P := complex_scaled_triangle_v74_candidate (z m) (z n) zm zn hne
  simp only [Nz] at P
  let s := (f.support.erase m).erase n
  have hn' : n ∈ f.support.erase m := Finset.mem_erase.mpr ⟨hmn.symm,hn⟩
  have splitZ : (∑ k ∈ f.support, z k) = z m+z n+∑ k ∈ s, z k := by
    have H := Finset.sum_erase_add f.support z hm
    have J := Finset.sum_erase_add (f.support.erase m) z hn'
    dsimp [s]; rw [← H,← J]; abel
  have splitN : (∑ k ∈ f.support, ‖f k‖) = ‖f m‖+‖f n‖+∑ k ∈ s, ‖f k‖ := by
    have H := Finset.sum_erase_add f.support (fun k => ‖f k‖) hm
    have J := Finset.sum_erase_add (f.support.erase m) (fun k => ‖f k‖) hn'
    dsimp [s]; rw [← H,← J]; abel
  rw [fourier_finsupp_partial]
  simp only [fourierPartial,Complex.ofReal_one,one_pow,one_mul]
  change ‖∑ k ∈ f.support, z k‖ < _
  rw [splitZ,splitN]
  calc
    _ ≤ ‖z m+z n‖+‖∑ k ∈ s, z k‖ := norm_add_le _ _
    _ ≤ ‖z m+z n‖+∑ k ∈ s, ‖f k‖ := by
      apply add_le_add_left
      simpa only [Nz] using norm_sum_le s z
    _ < _ := add_lt_add_right P _

/-- Actual mixed l2 norm for finite inputs, by absolute agreement with the
unitary Hartley synthesis, not a sampled FFT. -/
theorem mixed_finite_norm_v74_candidate {d : ℕ} (f g : FinSeq d) :
    seqNorm 1 2 (convHF 1 f g) = freqNorm 1 2 (fun y => fourier 1 f y*jointHartley 1 g y) := by
  have hf := finsupp_seqMem 1 (by norm_num) 1 one_ne_zero f
  have hg := finsupp_seqMem 1 (by norm_num) 1 one_ne_zero g
  have hm := convHF_mem_one 1 (by norm_num) f g hf hg
  have hm2 := seqMem_embedding_candidate 1 (by norm_num) 1 2 (by norm_num) (by norm_num) _ hm
  have E := weightedSynthesis_absolute_agreement_candidate .joint 1 (by norm_num) _ hm hm2
  rw [physicalSeries_joint] at E
  rw [← weightedSynthesis_norm_candidate .joint 1 (by norm_num) _ hm2, freqNorm,
    eLpNorm_congr_ae E]
  unfold freqNorm
  apply eLpNorm_congr_ae
  exact Eventually.of_forall (mixed_convolution_factorization 1 (by norm_num) f g hf hg)

/-- Strictness for two distinct nonzero coefficients, all positive spacings.
This is formulated on c00, the domain of the printed optimal constants. -/
theorem mixed_two_support_strict_v74_candidate {d : ℕ} (h : ℝ) (hh : 0 < h)
    (f g : FinSeq d) (hg : g ≠ 0) (m n : Lattice d)
    (hm : m ∈ f.support) (hn : n ∈ f.support) (hmn : m ≠ n) :
    seqNorm h 2 (convHF h f g) < seqNorm h 1 f*seqNorm h 2 g := by
  suffices H : seqNorm 1 2 (convHF 1 f g) < seqNorm 1 1 f * seqNorm 1 2 g by
    have ha : Targets.YoungAdmissible 1 2 2 := by norm_num [Targets.YoungAdmissible]
    have J := strict_young_weight_v73_candidate (@convHF d) h hh 1 2 2
      ha (convHF_scale h) f g 1 (by simpa only [one_mul] using H)
    simpa only [one_mul] using J
  let M := ∑ k ∈ f.support, ‖f k‖
  have hM : 0 < M := (norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hm)).trans_le
    (Finset.single_le_sum (fun k _ => norm_nonneg (f k)) hm)
  have hf := finsupp_seqMem 1 (by norm_num) 1 one_ne_zero f
  have fs := seqMem_one_summable 1 (by norm_num) f hf
  have hs : (∑' k, ‖f k‖) = M := tsum_eq_sum (fun k hk => by simp [Finsupp.notMem_support_iff.mp hk])
  have bA (y : Frequency d) : ‖fourier 1 f y‖ ≤ M := by
    simpa [hs] using fourier_l1_bound 1 (by norm_num) f fs y
  obtain ⟨hc,N,bG⟩ := charPoly_continuous_bounded (charPoly_joint g)
  have hgN : freqNorm 1 2 (jointHartley 1 g) ≠ 0 := by
    rw [joint_finite_l2_candidate]
    exact seqNorm_ne_zero_of_ne_zero 1 (by norm_num) 2 (by norm_num) g (fun E => hg (Finsupp.ext (congrFun E)))
  have J := strict_multiplier_v73_candidate (fourier 1 f) (jointHartley 1 g)
    (fourier_continuous 1 (by norm_num) f fs) hc M N hM ((norm_nonneg _).trans (bG 0))
    bA bG (fourier_two_support_ae_strict_v74_candidate f m n hm hn hmn) hgN
  have EN : ENNReal.ofReal M = seqNorm 1 1 f := by
    rw [seqNorm_one_real_sum 1 (by norm_num) f fs,hs]; simp
  rw [mixed_finite_norm_v74_candidate,← EN,← joint_finite_l2_candidate]
  exact J

end Hartley
