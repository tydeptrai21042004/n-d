import Hartley.Extensions.WaveSeries

open scoped BigOperators
namespace Hartley

/-- Reflection commutes with the manuscript's difference operator on every
sequence, without integrability, density or finite-support premises. -/
theorem laplacian_reflection_v47_candidate {d : ℕ} (h : ℝ) (f : Seq d) :
    laplacian h (reflect f) = reflect (laplacian h f) := by
  funext n
  simp only [laplacian,reflect,neg_add_rev,neg_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [show -basisVec j + -n = -n-basisVec j by abel,
      show basisVec j + -n = -n+basisVec j by abel]
  ring

/-- The joint Hartley transform diagonalizes the actual l1 Laplacian.
The full Hilbert extension is a separate obligation. -/
theorem laplacian_joint_symbol_v47_candidate {d : ℕ} (h : ℝ) (hh : 0 < h) (f : Seq d) (hf : SeqMem h 1 f)
    (y : Frequency d) : jointHartley h (laplacian h f) y = -(omega h y : ℂ)*jointHartley h f y := by
  have hm := laplacian_lp_mem_candidate h hh 1 le_rfl f hf
  rw [joint_series_conversion h (laplacian h f) (seqMem_one_summable h hh _ hm),
      joint_series_conversion h f (seqMem_one_summable h hh _ hf)]
  rw [laplacianSymbol_v36_candidate d h f hh hf,laplacianSymbol_v36_candidate d h f hh hf,omega_even]
  ring

end Hartley
