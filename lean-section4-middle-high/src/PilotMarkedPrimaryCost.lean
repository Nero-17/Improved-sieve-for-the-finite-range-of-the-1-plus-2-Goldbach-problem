import PilotMarkedBandReciprocal

namespace UnifiedSievePilot

structure MarkedBandInput where
  lowerEdge : ℕ
  upperEdge : ℕ
  possibleGate : ℕ
  certainGate : ℕ

def markedBandPrimaryNumerator (cap : ℕ) (band : MarkedBandInput) : ℤ :=
  let tally := markedGateSample cap band.possibleGate band.certainGate
  let reciprocal := (markedBandCensus cap band.lowerEdge band.upperEdge).2
  ((tally.positive : ℤ) - tally.negative) * reciprocal

def markedPrimaryDenominator (cap : ℕ) : ℕ :=
  32 * rootVolumeNumerator (rootPrimes cap) * markedReciprocalScale

noncomputable def markedPrimaryPrice (cap : ℕ) (bands : List MarkedBandInput) : ℝ :=
  ((bands.map (markedBandPrimaryNumerator cap)).sum : ℝ) / markedPrimaryDenominator cap

theorem markedPrimaryPrice_le_certificate (cap : ℕ) (bands : List MarkedBandInput)
    (ticks scale : ℕ) (scalePositive : 0 < scale) (volumePositive : 0 < markedPrimaryDenominator cap)
    (checked : (scale : ℤ) * (bands.map (markedBandPrimaryNumerator cap)).sum ≤
      (ticks : ℤ) * markedPrimaryDenominator cap) :
    markedPrimaryPrice cap bands ≤ (ticks : ℝ) / scale := by
  unfold markedPrimaryPrice
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr volumePositive) (Nat.cast_pos.mpr scalePositive)).mpr
  rw [mul_comm _ (scale : ℝ)]
  exact_mod_cast checked

#print axioms markedPrimaryPrice_le_certificate

end UnifiedSievePilot
