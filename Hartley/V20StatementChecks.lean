import Hartley.InfinityCompression
import Hartley.FourthMomentWitness
import Hartley.SeparableFiniteGram
import Hartley.ReconstructionComplete

namespace Hartley

-- Independent original targets. These checks are part of the default root build.
example : Targets.JointDimensionInvariance := joint_dimension_all_candidate
example : Targets.FrequencyCompressionNorms := frequencyCompressionNorms_candidate
example : Targets.ImprovedFourThirds := improved_four_thirds_candidate

-- The remaining clauses of thm:HY-Hd, thm:HY-Ht, and the full L² extension
-- are not certified merely by these exact endpoint/finite-support statements.
#check C_fourier_one_candidate
#check C_two_all_candidate
#check tensorization_one_candidate
#check strict_separation_one_candidate
#check improved_four_thirds_joint_candidate
#check inverseFourier_finsupp_weighted
#check inverseHartley_finsupp_weighted
#check inverseSep_finsupp_one
#check joint_parseval_finsupp_one
#check sep_parseval_finsupp_one
#check fourier_parseval_finsupp_one
#check finiteInverse_weighted_sup_candidate
#check finiteInverse_sparse_attainment
#check closed_loop_sup_candidate

end Hartley
