import Hartley.FiniteInversion
import Hartley.MultiplierBounds

namespace Hartley

example : Targets.Scaling := scaling_candidate

-- The forward norm limit is still required; this is deliberately not an
-- unconditional example of Targets.JointDimensionInvariance.
#check joint_dimension_from_norm_limit
#check inverseFourier_finsupp_one
#check hartley_character_pair_one
#check finite_character_integrals_eventual

end Hartley
