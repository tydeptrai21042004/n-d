import Hartley.Extensions.EndpointCompletion
import Hartley.TensorReflectionSharp
import Hartley.AbsoluteInversion
import Hartley.HilbertOperators

open MeasureTheory
open scoped BigOperators ENNReal
namespace Hartley

/-- Spacing invariance also holds for the actual separable product. -/
theorem convSep_scale_candidate {d : ℕ} (h : ℝ) (f g : Seq d) :
    convSep h f g = fun n => (h : ℂ)^d * convSep 1 f g n := by
  unfold convSep
  rw [convF_scale]
  have H := (reflection_sequence_linear_candidate d).2.2.2
  -- SequenceLinear includes scalar homogeneity; no norm estimates are needed.
  exact H.2 ((h : ℂ)^d) (convF 1 (tensorPhi f) (tensorPhi g))

/-- Factorization transfers an actual one-dimensional output to the tensor
product. The premise is an equality of sequences, not a sharp norm assumption. -/
theorem tensor_convolution_output_candidate (d : ℕ) (f g u : FinSeq 1)
    (H : convH 1 f g = (u : Seq 1)) :
    convSep 1 (tensorWitness d f) (tensorWitness d g) = (tensorWitness d u : Seq d) := by
  have mem {k : ℕ} (v : FinSeq k) : SeqMem 1 1 v :=
    finsupp_seqMem 1 (by norm_num) 1 one_ne_zero v
  apply sep_absolute_injective_candidate 1 (by norm_num)
  · exact convSep_mem_one 1 (by norm_num) _ _ (mem _) (mem _)
  · exact mem _
  · funext y
    rw [separable_convolution_factorization 1 (by norm_num) _ _ (mem _) (mem _),
      tensorWitness_transform, tensorWitness_transform, tensorWitness_transform,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    rw [← H, joint_convolution_factorization 1 (by norm_num) _ _ (mem _) (mem _)]

/-- Concrete finite output for the unit-point witness at indices 1 and 2. -/
noncomputable def sepEndpointOutput : FinSeq 1 :=
  (1/2 : ℂ) • endpointWitness 1 1 (-1)

theorem sepEndpointOutput_eq_candidate :
    convH 1 (Finsupp.single (endpointLine 1 1) (1 : ℂ))
      (Finsupp.single (endpointLine 1 2) (1 : ℂ)) = (sepEndpointOutput : Seq 1) := by
  classical
  funext n
  have E : n = endpointLine 1 (n 0) := by
    funext j
    have J : j = 0 := Subsingleton.elim _ _
    simp [endpointLine,J]
  rw [E,convH_point_left]
  simp only [endpointLine_sub,endpointLine_add,endpointLine_neg,
    Finsupp.single_apply,(endpointLine_injective 1 (by decide)).eq_iff,
    sepEndpointOutput,Finsupp.smul_apply,smul_eq_mul,endpointWitness_axis 1 (by decide)]
  split_ifs <;> first | omega | norm_num | ring

/-- The actual sharp lower bound 2^d, independent of any proposed upper bound. -/
theorem sep_one_one_lower_candidate (d : ℕ) (h : ℝ) (hh : 0 < h) :
    (2 : ℝ≥0∞)^d ≤ Targets.K (@convSep d) h 1 1 1 := by
  let f : FinSeq 1 := Finsupp.single (endpointLine 1 1) 1
  let g : FinSeq 1 := Finsupp.single (endpointLine 1 2) 1
  have hf : f ≠ 0 := by simp [f]
  have hg : g ≠ 0 := by simp [g]
  have U : (2 : ℝ≥0∞) ≤ seqNorm 1 1 sepEndpointOutput := by
    rw [← sepEndpointOutput_eq_candidate]
    exact H_one_one_axis_witness_candidate 1 (by decide)
  have ha : Targets.YoungAdmissible 1 1 1 := by simp [Targets.YoungAdmissible]
  rw [K_weight_invariant _ h hh 1 1 1 ha (convSep_scale_candidate h)]
  have J := K_ge_pair (@convSep d) 1 1 1 1 (tensorWitness d f) (tensorWitness d g)
    (tensorWitness_nonzero d f hf) (tensorWitness_nonzero d g hg)
  rw [tensor_convolution_output_candidate d f g sepEndpointOutput sepEndpointOutput_eq_candidate,
    tensorWitness_seqNorm _ 1 one_ne_zero ENNReal.one_ne_top,
    tensorWitness_seqNorm _ 1 one_ne_zero ENNReal.one_ne_top,
    tensorWitness_seqNorm _ 1 one_ne_zero ENNReal.one_ne_top] at J
  have F : seqNorm 1 1 f = 1 := unit_point_norm 1 one_ne_zero _
  have G : seqNorm 1 1 g = 1 := unit_point_norm 1 one_ne_zero _
  simp only [F,G,one_pow,one_mul,div_one] at J
  exact (pow_le_pow_left' U d).trans J

end Hartley
