import Hartley.Extensions.HeatConsequences
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace Hartley

/-! V47: actual weighted l1 power series for both wave kernels.
The proof candidates below use the exact inverse Fourier kernel definitions,
not finite grids or additional assumptions about the kernels. -/

noncomputable def waveAPower {d : ℕ} (h : ℝ) (hh : 0 < h) : ℕ → FourierL1Carrier d
  | 0 => physicalL1Unit h hh
  | k+1 => physicalL1Coefficients h hh (-laplacian h (physicalL1Sequence h (waveAPower h hh k)))
      ((laplacian_lp_mem_candidate h hh 1 le_rfl _ (physicalL1Sequence_mem_candidate h hh _)).neg)

theorem waveAPower_norm_v47_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (k : ℕ) :
    ‖waveAPower (d:=d) h hh k‖ ≤ (4*(d:ℝ)/h^2)^k := by
  have hM : 0 ≤ 4*(d:ℝ)/h^2 := by positivity
  induction k with
  | zero =>
    have H := physicalL1_norm_candidate h hh (delta h (0:Lattice d)) (delta_mem_one h hh)
    rw [delta_norm_one_candidate h hh] at H
    have J := congrArg ENNReal.toReal H
    simpa [waveAPower,physicalL1Unit,ENNReal.toReal_ofReal (norm_nonneg _)] using J.le
  | succ k ih =>
    have H := laplacian_lp_bound_candidate h hh 1 le_rfl (physicalL1Sequence h (waveAPower (d:=d) h hh k))
    rw [physicalL1Sequence_norm_candidate h hh,← ENNReal.ofReal_mul hM] at H
    have E : ENNReal.ofReal ‖waveAPower (d:=d) h hh (k+1)‖ =
        seqNorm h 1 (laplacian h (physicalL1Sequence h (waveAPower (d:=d) h hh k))) := by
      rw [waveAPower,physicalL1_norm_candidate]
      rw [show -laplacian h (physicalL1Sequence h (waveAPower (d:=d) h hh k)) =
        fun n => (-1:ℂ)*laplacian h (physicalL1Sequence h (waveAPower h hh k)) n by ext n; simp]
      rw [seqNorm_scalar]
      simp
    rw [← E] at H
    have B := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (norm_nonneg _))).mp H
    rw [pow_succ']
    exact B.trans (mul_le_mul_of_nonneg_left ih hM)

theorem waveAPower_symbol_v47_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (k : ℕ) (y : Frequency d) :
    heatFourierEval h hh y (waveAPower h hh k) = (omega h y : ℂ)^k := by
  induction k with
  | zero =>
    change fourier h (physicalL1Sequence h (physicalL1Unit h hh)) y = _
    rw [physicalL1Unit,physicalL1_left_candidate,fourier_delta_zero_candidate h hh]
    simp
  | succ k ih =>
    change fourier h (physicalL1Sequence h (waveAPower h hh (k+1))) y = _
    rw [waveAPower,physicalL1_left_candidate]
    rw [show -laplacian h (physicalL1Sequence h (waveAPower (d:=d) h hh k)) =
      (-1:ℂ) • laplacian h (physicalL1Sequence h (waveAPower h hh k)) by ext n; simp]
    rw [fourier_smul_v36_candidate,laplacianSymbol_v36_candidate d h _ hh (physicalL1Sequence_mem_candidate h hh _)]
    change (-1:ℂ) * (-(omega h y : ℂ) * heatFourierEval h hh y (waveAPower h hh k)) = _
    rw [ih,pow_succ']; ring

/-- j=0 is cosine, j=1 is the time-integrated sine. -/
noncomputable def waveSeriesTerm {d : ℕ} (h c t : ℝ) (hh : 0 < h) (j k : ℕ) : FourierL1Carrier d :=
  ((((-1:ℝ)^k * (c*t)^(2*k) * t^j / (Nat.factorial (2*k+j):ℝ) : ℝ):ℂ)) • waveAPower h hh k

noncomputable def waveSeriesCarrier {d : ℕ} (h c t : ℝ) (hh : 0 < h) (j : ℕ) : FourierL1Carrier d :=
  ∑' k : ℕ, waveSeriesTerm h c t hh j k

noncomputable def waveBeta (d : ℕ) (h c : ℝ) : ℝ := 2*c*Real.sqrt d/h

theorem waveBeta_sq_v47_candidate (d : ℕ) (h c : ℝ) (_hh : 0 < h) :
    waveBeta d h c ^ 2 = c^2 * (4*(d:ℝ)/h^2) := by
  unfold waveBeta
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ d)]
  ring

theorem waveSeries_majorant_v47_candidate {d : ℕ} (h c t : ℝ) (hh : 0 < h) (hc : 0 < c) (ht : 0 ≤ t)
    (hd : 0 < d) (j k : ℕ) :
    ‖waveSeriesTerm (d:=d) h c t hh j k‖ ≤
      ((waveBeta d h c*t)^(2*k+j)/(Nat.factorial (2*k+j):ℝ))/(waveBeta d h c)^j := by
  let β := waveBeta d h c
  have hb : 0 < β := by dsimp [β,waveBeta]; positivity
  have hct : 0 ≤ c*t := mul_nonneg hc.le ht
  have hcoef : 0 ≤ (c*t)^(2*k)*t^j/(Nat.factorial (2*k+j):ℝ) := by positivity
  have hfac : (Nat.factorial (2*k+j):ℝ) ≠ 0 := by positivity
  have H : (c*t)^(2*k)*(4*(d:ℝ)/h^2)^k = (β*t)^(2*k) := by
    calc
      _ = ((c*t)^2*(4*(d:ℝ)/h^2))^k := by rw [pow_mul (c*t) 2 k,mul_pow ((c*t)^2) (4*(d:ℝ)/h^2) k]
      _ = ((β*t)^2)^k := by
        congr 1
        rw [mul_pow β t,show β^2 = c^2*(4*(d:ℝ)/h^2) from waveBeta_sq_v47_candidate d h c hh,mul_pow c t]
        ring
      _ = _ := (pow_mul _ _ _).symm
  have E : |(-1:ℝ)^k * (c*t)^(2*k)*t^j / (Nat.factorial (2*k+j):ℝ)| =
      (c*t)^(2*k)*t^j / (Nat.factorial (2*k+j):ℝ) := by
    rw [abs_div,abs_mul,abs_mul,abs_pow (-1:ℝ) k,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (by positivity : 0 ≤ (c*t)^(2*k)),abs_of_nonneg (by positivity : 0 ≤ t^j),abs_of_nonneg (by positivity : 0 ≤ (Nat.factorial (2*k+j):ℝ))]
  rw [waveSeriesTerm,norm_smul,Complex.norm_real,Real.norm_eq_abs,E]
  calc
    _ ≤ ((c*t)^(2*k)*t^j/(Nat.factorial (2*k+j):ℝ))*(4*(d:ℝ)/h^2)^k :=
      mul_le_mul_of_nonneg_left (waveAPower_norm_v47_candidate h hh k) hcoef
    _ = ((β*t)^(2*k+j)/(Nat.factorial (2*k+j):ℝ))/β^j := by
      rw [show (c*t)^(2*k)*t^j/(Nat.factorial (2*k+j):ℝ)*(4*(d:ℝ)/h^2)^k =
        ((c*t)^(2*k)*(4*(d:ℝ)/h^2)^k)*t^j/(Nat.factorial (2*k+j):ℝ) by ring,H,pow_add,mul_pow β t]
      field_simp [hb.ne',hfac]
      ring

/-- Both the summability and the norm estimate follow from a HasSum of the
majorant. No convergence assumption is added to the manuscript targets. -/
theorem waveSeries_bounds_v47_candidate {d : ℕ} (h c t : ℝ) (hh : 0 < h) (hc : 0 < c) (ht : 0 ≤ t) (hd : 0 < d) :
    (Summable (waveSeriesTerm (d:=d) h c t hh 0) ∧ ‖waveSeriesCarrier (d:=d) h c t hh 0‖ ≤ Real.cosh (waveBeta d h c*t)) ∧
    (Summable (waveSeriesTerm (d:=d) h c t hh 1) ∧ ‖waveSeriesCarrier (d:=d) h c t hh 1‖ ≤ Real.sinh (waveBeta d h c*t)/waveBeta d h c) := by
  let β := waveBeta d h c
  have H0 : HasSum (fun k : ℕ => ((β*t)^(2*k+0)/(Nat.factorial (2*k+0):ℝ))/β^0) (Real.cosh (β*t)) := by
    simpa using Real.hasSum_cosh (β*t)
  have H1 : HasSum (fun k : ℕ => ((β*t)^(2*k+1)/(Nat.factorial (2*k+1):ℝ))/β^1) (Real.sinh (β*t)/β) := by
    simpa using (Real.hasSum_sinh (β*t)).div_const β
  have S0 : Summable (waveSeriesTerm (d:=d) h c t hh 0) := H0.summable.of_norm_bounded (waveSeries_majorant_v47_candidate h c t hh hc ht hd 0)
  have S1 : Summable (waveSeriesTerm (d:=d) h c t hh 1) := H1.summable.of_norm_bounded (waveSeries_majorant_v47_candidate h c t hh hc ht hd 1)
  exact ⟨⟨S0,S0.hasSum.norm_le_of_bounded H0 (waveSeries_majorant_v47_candidate h c t hh hc ht hd 0)⟩,
    ⟨S1,S1.hasSum.norm_le_of_bounded H1 (waveSeries_majorant_v47_candidate h c t hh hc ht hd 1)⟩⟩

/-- Exact evaluation after the continuous Fourier functional is applied. -/
theorem waveSeries_fourier_v47_candidate {d : ℕ} (h c t : ℝ) (hh : 0 < h) (j : ℕ) (y : Frequency d)
    (hs : Summable (waveSeriesTerm (d:=d) h c t hh j)) :
    fourier h (physicalL1Sequence h (waveSeriesCarrier h c t hh j)) y =
      ∑' k : ℕ, (((-1:ℝ)^k*(c*t)^(2*k)*t^j*(omega h y)^k/(Nat.factorial (2*k+j):ℝ):ℝ):ℂ) := by
  change heatFourierEval h hh y (waveSeriesCarrier h c t hh j) = _
  unfold waveSeriesCarrier
  rw [← (hs.hasSum.mapL (heatFourierEval h hh y)).tsum_eq]
  apply tsum_congr
  intro k
  rw [waveSeriesTerm,map_smul,smul_eq_mul,waveAPower_symbol_v47_candidate]
  push_cast; ring

/-- The scalar cosine and sine series are evaluated including zero frequency. -/
theorem wave_scalar_series_v47_candidate {d : ℕ} (h c t : ℝ) (hc : 0 < c) (y : Frequency d) :
    (∑' k : ℕ, (((-1:ℝ)^k*(c*t)^(2*k)*t^0*(omega h y)^k/(Nat.factorial (2*k+0):ℝ):ℝ):ℂ)) = waveCosSymbol h c t y ∧
    (∑' k : ℕ, (((-1:ℝ)^k*(c*t)^(2*k)*t^1*(omega h y)^k/(Nat.factorial (2*k+1):ℝ):ℝ):ℂ)) = waveSinSymbol h c t y := by
  let x := c*t*Real.sqrt (omega h y)
  have hx (k : ℕ) : x^(2*k) = (c*t)^(2*k)*(omega h y)^k := by
    rw [show x = c*t*Real.sqrt (omega h y) from rfl,mul_pow,pow_mul (Real.sqrt (omega h y)),Real.sq_sqrt (omega_nonnegative h y)]
  constructor
  · unfold waveCosSymbol
    rw [← Complex.ofReal_tsum,Real.cos_eq_tsum]
    congr 1
    apply tsum_congr; intro k
    rw [hx]; simp; ring
  · by_cases ho : omega h y = 0
    · rw [waveSinSymbol,if_pos ho,tsum_eq_single 0]
      · simp
      · intro k hk; simp [ho,zero_pow hk]
    · have hz : c*Real.sqrt (omega h y) ≠ 0 := (mul_pos hc (Real.sqrt_pos.2 (lt_of_le_of_ne (omega_nonnegative h y) (Ne.symm ho)))).ne'
      rw [waveSinSymbol,if_neg ho,← Complex.ofReal_tsum,Real.sin_eq_tsum,← tsum_div_const]
      congr 1
      apply tsum_congr; intro k
      rw [pow_succ x (2*k),hx,pow_one]
      change _ = (-1:ℝ)^k*((c*t)^(2*k)*(omega h y)^k*(c*t*Real.sqrt (omega h y)))/_ / _
      apply (eq_div_iff hz).mpr
      ring

/-- The actual inverse Fourier kernels are the two constructed l1 series. -/
theorem waveKernel_bridge_v47_candidate {d : ℕ} (h c t : ℝ) (hh : 0 < h) (hc : 0 < c) (ht : 0 ≤ t) (hd : 0 < d) :
    waveCosKernel (d:=d) h c t = physicalL1Sequence h (waveSeriesCarrier h c t hh 0) ∧
    waveSinKernel (d:=d) h c t = physicalL1Sequence h (waveSeriesCarrier h c t hh 1) := by
  have H := waveSeries_bounds_v47_candidate (d:=d) h c t hh hc ht hd
  have Fc : fourier h (physicalL1Sequence h (waveSeriesCarrier (d:=d) h c t hh 0)) = waveCosSymbol h c t := by
    funext y; rw [waveSeries_fourier_v47_candidate h c t hh 0 y H.1.1,(wave_scalar_series_v47_candidate h c t hc y).1]
  have Fs : fourier h (physicalL1Sequence h (waveSeriesCarrier (d:=d) h c t hh 1)) = waveSinSymbol h c t := by
    funext y; rw [waveSeries_fourier_v47_candidate h c t hh 1 y H.2.1,(wave_scalar_series_v47_candidate h c t hc y).2]
  exact ⟨by rw [waveCosKernel,← Fc,inverseFourier_absolute_candidate h hh _ (physicalL1Sequence_mem_candidate h hh _)],
    by rw [waveSinKernel,← Fs,inverseFourier_absolute_candidate h hh _ (physicalL1Sequence_mem_candidate h hh _)]⟩

theorem waveKernel_properties_v47_candidate {d : ℕ} (h c t : ℝ) (hh : 0 < h) (hc : 0 < c) (ht : 0 ≤ t) (hd : 0 < d) :
    (SeqMem h 1 (waveCosKernel (d:=d) h c t) ∧ seqNorm h 1 (waveCosKernel (d:=d) h c t) ≤ ENNReal.ofReal (Real.cosh (waveBeta d h c*t)) ∧ fourier h (waveCosKernel (d:=d) h c t) = waveCosSymbol h c t) ∧
    (SeqMem h 1 (waveSinKernel (d:=d) h c t) ∧ seqNorm h 1 (waveSinKernel (d:=d) h c t) ≤ ENNReal.ofReal (Real.sinh (waveBeta d h c*t)/waveBeta d h c) ∧ fourier h (waveSinKernel (d:=d) h c t) = waveSinSymbol h c t) := by
  have H := waveSeries_bounds_v47_candidate (d:=d) h c t hh hc ht hd
  obtain ⟨Ec,Es⟩ := waveKernel_bridge_v47_candidate (d:=d) h c t hh hc ht hd
  rw [Ec,Es]
  refine ⟨⟨physicalL1Sequence_mem_candidate h hh _,?_,?_⟩,⟨physicalL1Sequence_mem_candidate h hh _,?_,?_⟩⟩
  · rw [physicalL1Sequence_norm_candidate h hh]; exact ENNReal.ofReal_le_ofReal H.1.2
  · funext y; rw [waveSeries_fourier_v47_candidate h c t hh 0 y H.1.1,(wave_scalar_series_v47_candidate h c t hc y).1]
  · rw [physicalL1Sequence_norm_candidate h hh]; exact ENNReal.ofReal_le_ofReal H.2.2
  · funext y; rw [waveSeries_fourier_v47_candidate h c t hh 1 y H.2.1,(wave_scalar_series_v47_candidate h c t hc y).2]

/-- Original manuscript target, with no assumed wave kernel estimates. -/
theorem waveBounds_v47_candidate : Targets.WaveBounds := by
  intro d h c t p f g hd hh hc ht hp hf hg
  have H := waveKernel_properties_v47_candidate (d:=d) h c t hh hc ht hd
  exact wave_bounds_from_kernels_v45_candidate h c t hh p hp f g hf hg H.1.1 H.2.1 _ _ H.1.2.1 H.2.2.1

/-- Evenness uses the exact full Fourier transform, not an approximation. -/
theorem waveKernel_even_v47_candidate {d : ℕ} (h c t : ℝ) (hh : 0 < h) (hc : 0 < c) (ht : 0 ≤ t) (hd : 0 < d) :
    reflect (waveCosKernel (d:=d) h c t) = waveCosKernel h c t ∧
    reflect (waveSinKernel (d:=d) h c t) = waveSinKernel h c t := by
  have H := waveKernel_properties_v47_candidate (d:=d) h c t hh hc ht hd
  constructor
  · apply fourier_absolute_injective_candidate h hh _ _ (seqMem_reflect h hh 1 one_ne_zero _ H.1.1) H.1.1
    funext y; rw [fourier_reflect,H.1.2.2,wave_cos_symbol_even]
  · apply fourier_absolute_injective_candidate h hh _ _ (seqMem_reflect h hh 1 one_ne_zero _ H.2.1) H.2.1
    funext y; rw [fourier_reflect,H.2.2.2,wave_sin_symbol_even]

/-- The original mixed Hartley representation on the complete Young domain. -/
theorem waveSolution_mixed_v47_candidate {d : ℕ} (h c t : ℝ) (hh : 0 < h) (hc : 0 < c) (ht : 0 ≤ t) (hd : 0 < d)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (f g : Seq d) (hf : SeqMem h p f) (hg : SeqMem h p g) :
    convHF h (waveCosKernel h c t) f + convHF h (waveSinKernel h c t) g = waveSolution h c f g t := by
  have H := waveKernel_properties_v47_candidate (d:=d) h c t hh hc ht hd
  have E := waveKernel_even_v47_candidate (d:=d) h c t hh hc ht hd
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  rw [(even_kernel_weighted h hh p hp0 _ f H.1.1 hf E.1).2,
    (even_kernel_weighted h hh p hp0 _ g H.2.1 hg E.2).2]
  rfl

end Hartley
