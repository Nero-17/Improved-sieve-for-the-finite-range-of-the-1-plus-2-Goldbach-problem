import ChenSections.MiddleRevisedCentralSelbergG7Lower
import ChenSections.MiddleRevisedCentralSelbergHarmonic

namespace ChenSections.MiddleRevised

/-- The shifted lower estimate for the actual squarefree Selberg denominator. -/
theorem upperSwitchSelbergG7Estimate {length : ℝ} (lengthLower : 90 ≤ length) :
    UpperSwitchSelbergG7Estimate length :=
  upperSwitchSelbergG7Estimate_of_harmonic lengthLower upperSwitchSelbergHarmonicOffset_bounds.1
    upperSwitchSelbergHarmonicOffset_bounds.2 (fun _ positive => upperSwitchSelbergCoprimeHarmonic_error positive)

#print axioms upperSwitchSelbergG7Estimate

end ChenSections.MiddleRevised
