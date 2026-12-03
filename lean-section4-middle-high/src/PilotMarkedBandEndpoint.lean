import PilotMarkedBandReciprocal

namespace UnifiedSievePilot

/-- Only the two prime-free edge gaps need to be checked to certify the
extreme primes used for the directed logarithm comparisons. -/
theorem markedBandPrimes_between {cap edgeLower edgeUpper first last prime : ℕ}
    (lowerGap : markedBandPrimes cap edgeLower (first - 1) = [])
    (upperGap : markedBandPrimes cap last edgeUpper = [])
    (member : prime ∈ markedBandPrimes cap edgeLower edgeUpper) :
    first ≤ prime ∧ prime ≤ last := by
  obtain ⟨aboveCap, aboveEdge, belowEdge, isPrime⟩ := mem_markedBandPrimes.mp member
  constructor
  · by_contra! below
    have crosses : prime ∈ markedBandPrimes cap edgeLower (first - 1) :=
      mem_markedBandPrimes.mpr ⟨aboveCap, aboveEdge, by omega, isPrime⟩
    rw [lowerGap] at crosses
    exact List.not_mem_nil crosses
  · by_contra! above
    have crosses : prime ∈ markedBandPrimes cap last edgeUpper :=
      mem_markedBandPrimes.mpr ⟨aboveCap, above, belowEdge, isPrime⟩
    rw [upperGap] at crosses
    exact List.not_mem_nil crosses

#print axioms markedBandPrimes_between

end UnifiedSievePilot
