import OrdinaryMarkedSpectrum
import OrdinaryCRTAverage

namespace UnifiedSievePilot

open scoped Classical

noncomputable section

/-- The two grouped primitive-character moments of the actual low marked
column use one shared integer path family. -/
theorem ordinaryPilotLowMarkedSpectrum {number : ℕ} (numberPositive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ Real.log (number : ℝ)) (right : Real.log (number : ℝ) ≤ (4667 / 100 : ℝ))
    {level : ℝ} (positive : 0 < level) (strictCap : (markedLabelScale : ℝ) * level < 3812500000)
    (possible certain : ℕ) (possiblePositive : 0 < possible) (certainPositive : 0 < certain) (gateOrder : certain ≤ possible)
    (lowerLevel : (certain : ℝ) / markedLabelScale ≤ level) (upperLevel : level ≤ (possible : ℝ) / markedLabelScale) :
    let length := Real.log (number : ℝ)
    let cap := ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))
    let tail := (rootPrimes cap).toFinset
    let eligible := ordinarySpectrumHead ∪ tail
    let coefficient := ordinaryCRTAvgCoefficient tail .upper length level
    let common := (rootPrimeProduct (rootPrimes cap) : ℝ)
    let mass := ((markedGateSample cap possible certain).absolute : ℝ) / (16 * common)
    let logs := (markedGateLogMoment cap possible pilotMarkedLogTick : ℝ) / (16 * (common * 100000000))
    ordinaryCRTFourierMoment eligible coefficient (fun _ => 1) ≤ (5 / 2 : ℝ) * mass ∧
      ordinaryCRTFourierMoment eligible coefficient (fun m => Real.log (m : ℝ)) ≤
        (5 / 2 : ℝ) * (logs + Real.log 105 / 2 * mass) := by
  dsimp only
  let length := Real.log (number : ℝ)
  let cap := ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))
  let tail := (rootPrimes cap).toFinset
  have containsEleven : 11 ∈ tail := by
    have caps : cap = 73 ∨ cap = 79 := by unfold cap ordinaryPilotRootCap; split <;> simp
    change 11 ∈ (rootPrimes cap).toFinset
    rcases caps with equality | equality
    · rw [equality, pilotRootPrimes73]; decide +kernel
    · rw [equality, pilotRootPrimes79]; decide +kernel
  have levelBound : level ≤ (19 / 40 : ℝ) := by
    norm_num [markedLabelScale] at strictCap
    linarith only [strictCap]
  have head := ordinaryPilotAverageHead105_moments numberPositive left right .upper levelBound
  have checked := ordinaryMarkedTailSpectrum_upper numberPositive left right tail ⟨11, containsEleven⟩ (by rfl)
    positive strictCap possible certain possiblePositive certainPositive gateOrder lowerLevel upperLevel
  have headLog : 0 ≤ Real.log 105 / 2 := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  constructor
  · exact head.1.trans (mul_le_mul_of_nonneg_left checked.1 (by norm_num))
  · exact head.2.trans (mul_le_mul_of_nonneg_left
      (add_le_add checked.2 (mul_le_mul_of_nonneg_left checked.1 headLog)) (by norm_num))

#print axioms ordinaryPilotLowMarkedSpectrum

end

end UnifiedSievePilot
