import PilotMarkedBandPartition

namespace UnifiedSievePilot

open MeasureTheory
open scoped BigOperators Classical

noncomputable section

private theorem markedRootCap_lt_lowMark {length : ℝ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ)) {mark : ℕ}
    (above : Real.exp ((3 / 32 : ℝ) * length) < (mark : ℝ)) :
    ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)) < mark := by
  have cutoffBound := (ordinaryPilot_primeCutoff left right).1
  unfold ordinaryPilotRootCap
  split_ifs with first
  · have exactBound : (73 : ℝ) < mark := by linarith
    exact_mod_cast exactBound
  · have exactBound : (79 : ℝ) < mark := (lt_of_not_ge first).trans above
    exact_mod_cast exactBound

def pilotMarkedBandCertificate {count : ℕ} {length : ℝ}
    (edge : ℕ → ℝ) (cap : ℕ) (bands : Fin count → MarkedBandInput) : Prop :=
  ∀ index : Fin count,
    let band := bands index
    ⌊edge index.val⌋₊ = band.lowerEdge ∧
      ⌊edge (index.val + 1)⌋₊ = band.upperEdge ∧
      0 < band.possibleGate ∧ 0 < band.certainGate ∧
      0 ≤ ((markedGateSample cap band.possibleGate band.certainGate).positive : ℝ) -
        (markedGateSample cap band.possibleGate band.certainGate).negative ∧
      ∀ mark : ℕ, cap < mark → mark.Prime → edge index.val < (mark : ℝ) →
        (mark : ℝ) ≤ edge (index.val + 1) →
        (band.certainGate : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
          ordinaryMarkedLevel length mark / length ≤ (band.possibleGate : ℝ) / markedLabelScale

/-- Real low-mark weights are bounded by summing the band certificate,
where every true mark is assigned to its unique exponential window. -/
theorem pilotMarkedLowPrincipal_upper {number count : ℕ} (numberPositive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ Real.log (number : ℝ))
    (right : Real.log (number : ℝ) ≤ (4667 / 100 : ℝ)) (windowCountPositive : 0 < count)
    (marks : Finset ℕ)
    (markSupport : ∀ mark ∈ marks, mark.Prime ∧
      Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ)) < (mark : ℝ) ∧
      (mark : ℝ) ≤ Real.exp ((21 / 80 : ℝ) * Real.log (number : ℝ)))
    (coordinates : Finset ℕ) (fallback : ↥coordinates)
    (included : (rootPrimes (ordinaryPilotRootCap
      (Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ))))).toFinset ⊆ coordinates)
    (bands : Fin count → MarkedBandInput)
    (checked : pilotMarkedBandCertificate (length := Real.log (number : ℝ))
      (markedBandPhysicalEdge (4643 / 100) (4667 / 100) count)
      (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ)))) bands) :
    let length := Real.log (number : ℝ)
    let cutoff := Real.exp ((3 / 32 : ℝ) * length)
    let cap := ordinaryPilotRootCap cutoff
    let primes := ordinaryPrimePrefix ⌊cutoff⌋₊
    let score := fun mark =>
      ∫ sample, (rosserMass rootPrimeDensity
        (actualLabelPass (ordinaryPhysicalLabel length (sieveSample coordinates sample))
          (ordinaryMarkedLevel length mark)) (primes.sort (· ≥ ·)) []).1
      ∂uniformLabelDraws coordinates
    ((rootPrimeProduct (rootPrimes cap) : ℝ) /
      (2 * (rootVolumeNumerator (rootPrimes cap) : ℝ))) *
      (∑ mark ∈ marks, (1 / ((mark : ℝ) - 1)) * score mark) ≤
      ∑ index : Fin count, (markedBandPrimaryNumerator cap (bands index) : ℝ) /
        markedPrimaryDenominator cap := by
  dsimp only
  let length := Real.log (number : ℝ)
  let cutoff := Real.exp ((3 / 32 : ℝ) * length)
  let cap := ordinaryPilotRootCap cutoff
  let edge := markedBandPhysicalEdge (4643 / 100) (4667 / 100) count
  let score := fun mark =>
    ∫ sample, (rosserMass rootPrimeDensity
      (actualLabelPass (ordinaryPhysicalLabel length (sieveSample coordinates sample))
        (ordinaryMarkedLevel length mark)) ((ordinaryPrimePrefix ⌊cutoff⌋₊).sort (· ≥ ·)) []).1
    ∂uniformLabelDraws coordinates
  let weight := fun mark : ℕ => (1 / ((mark : ℝ) - 1)) * score mark
  have windowEnds := markedBandPhysicalEdge_first_last (left := (4643 / 100 : ℝ))
    (right := (4667 / 100 : ℝ)) windowCountPositive
  have cover : ∀ mark ∈ marks, edge 0 < (mark : ℝ) ∧ (mark : ℝ) ≤ edge count := by
    intro mark member
    change markedBandPhysicalEdge _ _ _ 0 < _ ∧ _ ≤ markedBandPhysicalEdge _ _ _ count
    rw [windowEnds.1, windowEnds.2]
    exact ⟨(Real.exp_le_exp.mpr (by linarith)).trans_lt (markSupport mark member).2.1,
      (markSupport mark member).2.2.trans (Real.exp_le_exp.mpr (by linarith))⟩
  have monotone : Monotone edge := markedBandPhysicalEdge_monotone (by norm_num) (by norm_num) _
  have capRegime : cap = 73 ∨ cap = 79 := by unfold cap ordinaryPilotRootCap; split <;> simp
  have commonPositive : 0 < rootPrimeProduct (rootPrimes cap) := by
    rcases capRegime with same | same
    · rw [same, pilotRootPrimes73]; decide +kernel
    · rw [same, pilotRootPrimes79]; decide +kernel
  have volumePositive : 0 < rootVolumeNumerator (rootPrimes cap) := by
    rcases capRegime with same | same
    · rw [same, pilotRootPrimes73]; decide +kernel
    · rw [same, pilotRootPrimes79]; decide +kernel
  change ((rootPrimeProduct (rootPrimes cap) : ℝ) /
    (2 * (rootVolumeNumerator (rootPrimes cap) : ℝ))) *
    (∑ mark ∈ marks, weight mark) ≤ _
  rw [markedBand_sum_partition edge monotone marks weight cover, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro index _
  let actual := marks.filter (fun mark : ℕ =>
    edge index.val < (mark : ℝ) ∧ (mark : ℝ) ≤ edge (index.val + 1))
  obtain ⟨floorLow, floorHigh, positivePossible, positiveCertain, nonnegative, directed⟩ := checked index
  apply markedBandPrincipalCost_upper cap (bands index) actual score _ commonPositive volumePositive nonnegative
  · intro mark member
    obtain ⟨marked, within⟩ := Finset.mem_filter.mp member
    obtain ⟨prime, above, _⟩ := markSupport mark marked
    obtain ⟨low, high⟩ := directed mark (markedRootCap_lt_lowMark left right above) prime within.1 within.2
    exact pilotMarkedRosserPrincipal_upper numberPositive left right above coordinates fallback included
      _ _ positivePossible positiveCertain low high
  · intro mark member
    obtain ⟨marked, within⟩ := Finset.mem_filter.mp member
    obtain ⟨prime, above, _⟩ := markSupport mark marked
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le floorLow floorHigh).mpr
    exact ⟨markedRootCap_lt_lowMark left right above, within.1, within.2, prime⟩

theorem markedBandPrice_list_sum (cap : ℕ) (bands : List MarkedBandInput) :
    (bands.map fun band => (markedBandPrimaryNumerator cap band : ℝ) / markedPrimaryDenominator cap).sum =
      markedPrimaryPrice cap bands := by
  induction bands with
  | nil => simp [markedPrimaryPrice]
  | cons band rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, markedPrimaryPrice, Int.cast_add, add_div]

#print axioms pilotMarkedLowPrincipal_upper

end

end UnifiedSievePilot
