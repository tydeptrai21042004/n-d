import Hartley.JointTransport
import Hartley.TransportAlgebra
import Hartley.TransformCompression

/-! These examples are elaboration checks against the independent Targets.
They do not claim the larger manuscript clauses absent from those Targets. -/
namespace Hartley

example : Targets.FourierYoung ∧ Targets.FourierFactorization :=
  ⟨fourierYoung_with_factorization_candidate.1, fourierYoung_with_factorization_candidate.2.1⟩

example : Targets.DimensionFreeYoung := dimensionFreeYoung_candidate

example : Targets.ConvRepresentation := convRepresentation_candidate

example : Targets.OperatorRepresentation := operatorRepresentation_candidate

example : Targets.FourierBasic := fourierBasic_candidate

example : Targets.FourierAlgebraLaws := fourierAlgebraLaws_candidate

example : Targets.BracewellFormula := bracewellFormula_candidate

example : Targets.EvenKernel := evenKernel_candidate

end Hartley
