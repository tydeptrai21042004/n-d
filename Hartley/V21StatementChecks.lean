import Hartley.PDEConsequences

open scoped ENNReal
namespace Hartley

-- Complete three-clause lower-bound specification for the latest manuscript.
def Targets.ImprovedFourThirdsAll : Prop :=
  (15107/9826 : ℝ≥0∞) ≤ (Targets.C (@jointHartley 1) 1 (4/3))^4 ∧
  (3/2 : ℝ≥0∞) < 15107/9826 ∧
  ∀ (d : ℕ) (h : ℝ), 0 < d → 0 < h →
    (15107/9826 : ℝ≥0∞) ≤ (Targets.C (@jointHartley d) h (4/3))^4 ∧
    (15107/9826 : ℝ≥0∞)^d ≤ (Targets.C (@sepHartley d) h (4/3))^4

-- This is a source proof candidate and will be checked in a real kernel build.
theorem improved_four_thirds_all_candidate : Targets.ImprovedFourThirdsAll := by
  refine ⟨improved_four_thirds_candidate, by norm_num, ?_⟩
  intro d h hd hh
  exact ⟨improved_four_thirds_joint_candidate d h hd hh,
    improved_four_thirds_sep_candidate d h hd hh⟩

example : Targets.ImprovedFourThirdsAll := improved_four_thirds_all_candidate
#check tensor_constant_lower_candidate
#check mixed_norm_power_candidate
#check tensorization_from_slice_bound_candidate
#check wiener_necessary_candidate
#check omega_range_candidate
#check interpolated_young_from_one_dim_candidate
#check heat_initial_candidate
#check heat_mass_from_kernel_candidate
#check wave_frequency_bound_candidate

end Hartley
