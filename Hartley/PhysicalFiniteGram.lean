import Hartley.SeparableFiniteGram

open MeasureTheory
open scoped BigOperators ENNReal
namespace Hartley

/-- General h normalization of the actual separable inverse on c00. -/
theorem inverseSep_finsupp_weighted_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : FinSeq d) :
    inverseSep h (sepHartley h f) = (f : Seq d) := by
  funext n
  unfold inverseSep
  have E (y : Frequency d) : (∏ j, (cas (h * (n j : ℝ)*y j) : ℂ)) =
      sepKernelOne n (physicalDilation h y) := by
    unfold sepKernelOne physicalDilation
    apply Finset.prod_congr rfl
    intro j hj
    congr 2 <;> ring
  simp_rw [sep_physical_scale h, E, mul_assoc]
  rw [integral_const_mul, integral_physical_dilation h hh _ (by
    apply (sep_continuous 1 (by norm_num) _ (finsupp_seqMem 1 (by norm_num) 1 one_ne_zero f)).mul
    unfold sepKernelOne cas
    fun_prop)]
  have H := congrFun (inverseSep_finsupp_one f) n
  change (∫ y, sepHartley 1 f y * sepKernelOne n y ∂freqMeasure d 1) = f n at H
  rw [H, Complex.real_smul]
  push_cast
  field_simp [hh.ne']

end Hartley
