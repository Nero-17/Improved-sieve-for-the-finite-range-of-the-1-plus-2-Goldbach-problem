import PilotMarkedPrimaryCost

namespace UnifiedSievePilot

open scoped BigOperators Classical

private theorem markedBandPrimeList_nodup (cap left right : ℕ) :
    (markedBandPrimes cap left right).Nodup := by
  unfold markedBandPrimes
  exact List.Nodup.filter _ (List.nodup_range' 1 (by decide))

/-- An outward Rosser bound for each actual mark combines with the exact
integer reciprocal census to give the normalized charge for its band. -/
theorem markedBandPrincipalCost_upper (cap : ℕ) (band : MarkedBandInput)
    (marks : Finset ℕ) (score : ℕ → ℝ)
    (belongs : ∀ p ∈ marks, p ∈ markedBandPrimes cap band.lowerEdge band.upperEdge)
    (commonPositive : 0 < rootPrimeProduct (rootPrimes cap))
    (volumePositive : 0 < rootVolumeNumerator (rootPrimes cap))
    (nonnegativeEstimate : 0 ≤
      ((markedGateSample cap band.possibleGate band.certainGate).positive : ℝ) -
        (markedGateSample cap band.possibleGate band.certainGate).negative)
    (pointwise : ∀ p ∈ marks, score p ≤
      (((markedGateSample cap band.possibleGate band.certainGate).positive : ℝ) -
        (markedGateSample cap band.possibleGate band.certainGate).negative) /
        (16 * (rootPrimeProduct (rootPrimes cap) : ℝ))) :
    ((rootPrimeProduct (rootPrimes cap) : ℝ) /
      (2 * (rootVolumeNumerator (rootPrimes cap) : ℝ))) *
      (∑ p ∈ marks, (1 / ((p : ℝ) - 1)) * score p) ≤
      (markedBandPrimaryNumerator cap band : ℝ) / markedPrimaryDenominator cap := by
  let primeList := markedBandPrimes cap band.lowerEdge band.upperEdge
  let reciprocal := fun p : ℕ => 1 / ((p : ℝ) - 1)
  let common : ℝ := rootPrimeProduct (rootPrimes cap)
  let volume : ℝ := rootVolumeNumerator (rootPrimes cap)
  let table := markedGateSample cap band.possibleGate band.certainGate
  let difference : ℝ := (table.positive : ℝ) - table.negative
  let estimate := difference / (16 * common)
  let ticks : ℝ := (markedBandCensus cap band.lowerEdge band.upperEdge).2
  have commonReal : 0 < common := Nat.cast_pos.mpr commonPositive
  have volumeReal : 0 < volume := Nat.cast_pos.mpr volumePositive
  have reciprocalNonneg (p : ℕ) (found : p ∈ primeList) : 0 ≤ reciprocal p := by
    have primeLarge := (mem_markedBandPrimes.mp found).2.2.2.one_lt
    have realLarge : (1 : ℝ) < p := by exact_mod_cast primeLarge
    exact div_nonneg zero_le_one (by linarith)
  have estimateNonneg : 0 ≤ estimate := div_nonneg nonnegativeEstimate (by positivity)
  have reciprocalBound : (∑ p ∈ marks, reciprocal p) ≤ ticks / markedReciprocalScale := by
    have contained : marks ⊆ primeList.toFinset :=
      fun p member => List.mem_toFinset.mpr (belongs p member)
    calc
      _ ≤ ∑ p ∈ primeList.toFinset, reciprocal p :=
        Finset.sum_le_sum_of_subset_of_nonneg contained
          (fun p member _ => reciprocalNonneg p (List.mem_toFinset.mp member))
      _ = (primeList.map reciprocal).sum := List.sum_toFinset _ (markedBandPrimeList_nodup _ _ _)
      _ ≤ _ := markedBandReciprocal_upper cap band.lowerEdge band.upperEdge
  have priced : (∑ p ∈ marks, reciprocal p * score p) ≤ ticks / markedReciprocalScale * estimate := by
    calc
      _ ≤ ∑ p ∈ marks, reciprocal p * estimate :=
        Finset.sum_le_sum fun p member =>
          mul_le_mul_of_nonneg_left (pointwise p member) (reciprocalNonneg p (belongs p member))
      _ = (∑ p ∈ marks, reciprocal p) * estimate := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right reciprocalBound estimateNonneg
  calc
    _ ≤ common / (2 * volume) * (ticks / markedReciprocalScale * estimate) :=
      mul_le_mul_of_nonneg_left priced (by positivity)
    _ = _ := by
      unfold markedBandPrimaryNumerator markedPrimaryDenominator
      push_cast
      change common / (2 * volume) * (ticks / (markedReciprocalScale : ℝ) *
        (difference / (16 * common))) =
        difference * ticks / (32 * volume * (markedReciprocalScale : ℝ))
      have scaleNe : (markedReciprocalScale : ℝ) ≠ 0 := by norm_num [markedReciprocalScale]
      field_simp [commonReal.ne', volumeReal.ne', scaleNe]
      <;> ring

#print axioms markedBandPrincipalCost_upper

end UnifiedSievePilot
