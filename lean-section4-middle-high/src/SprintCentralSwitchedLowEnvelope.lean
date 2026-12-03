import SprintTailSwitchedLegacyLowEnvelope
import SprintTailSwitchedLegacyTransport

namespace ChenSections.MiddleRevised

open Finset Real
open private low_character_geometry from SprintTailSwitchedLegacyLowEnvelope

/-- The positive low-conductor block-norm sum frozen at the first middle length. -/
theorem centralSwitched_legacyLowEnvelope_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (numberPositive : 0 < N) (lower : 90 ≤ log (N : ℝ)) :
    (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
      ∑ pair ∈ upperSwitchSelbergLowPairs N (log (N : ℝ)) selected,
        ‖UnifiedSievePilot.sprintTailSwitchedLegacyBlock lower selected pair‖) ≤
      (8 * upperSwitchSelbergHeadDensity N) *
        ((sqrt (N : ℝ) * commonFrequencyLowWindowPrice 90 1.84523 0.209 0.61304 4.212 (log (N : ℝ))) *
          (0.229 * (0.138 * commonFrequencyHarmonicUpper (upperSwitchSelbergLevel (log (N : ℝ))) *
            commonFrequencyCut (log (N : ℝ)) * sqrt (upperSwitchSelbergLevel (log (N : ℝ)))))) := by
  refine sprintTailSwitched_legacyLowEnvelope_le lower (mul_nonneg (sqrt_nonneg _)
    (commonFrequency_lowWindowPrice_nonneg le_rfl lower (by norm_num) (by norm_num))) _ ?_
  intro selected selectedIn pair pairIn characters charactersIn
  obtain ⟨modulusPositive, shortPositive, conductor, modulusUpper, conductorUpper⟩ :=
    low_character_geometry lower selectedIn pairIn (characters := characters) charactersIn
  let : NeZero (commonFrequencyHeadModulus selected * pair.primitiveModulus) := ⟨modulusPositive.ne'⟩
  exact commonFrequency_lowPrimeValue_ninety_le (upperSwitchSelbergGluedCharacter characters) conductor
    numberPositive shortPositive lower modulusUpper conductorUpper

#print axioms centralSwitched_legacyLowEnvelope_le

end ChenSections.MiddleRevised
