import SprintCentralAbelRosser
import SprintOrdinaryAPActualPrincipal

namespace UnifiedSievePilot

open Real Finset
open scoped ENNReal

noncomputable section

private theorem centralRejectionMass_finite (phase : Bool) (level : ℝ)
    {cutoff : ℝ} (positive : 0 < cutoff) (atMostOne : cutoff ≤ 1) :
    continuousFirstRejectionMass phase level cutoff 1 ≠ ⊤ := by
  rw [continuousFirstRejectionMass_scale phase level cutoff 1 positive, div_self positive.ne']
  have topAtLeastOne : 1 ≤ 1 / cutoff :=
    (le_div_iff₀ positive).mpr (by simpa using atMostOne)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (continuousFirstRejectionMass_finite phase (level / cutoff) topAtLeastOne).ne

/-- The actual ordinary root column uses the unmarked rejection integral
at any certified lower cutoff, together with the exact signed AP error. -/
theorem centralActualOrdinary_root_column {N : ℕ} {cutoff : ℝ} (even : Even N)
    (positive : 0 < N) (lengthPositive : 0 < log (N : ℝ))
    (aboveHead : (7 : ℝ) < exp ((3 / 32) * log (N : ℝ)))
    (cutoffPositive : 0 < cutoff) (cutoffAtMostOne : cutoff ≤ 1)
    (cutoffBound : cutoff ≤ ordinaryPrimeVolumeBefore (exp ((3 / 32) * log (N : ℝ))) / (5 / 16))
    (bases : Finset ℕ) :
    (1 - (continuousFirstRejectionMass false ((19 / 40) / (3 / 32)) cutoff 1).toReal) *
        sieveScale N +
      ordinaryRosserAPError N 1 bases (ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊)
        .lower (ordinaryUnmarkedLevel (log (N : ℝ))) ≤ ordinaryPrunedSievedColumn N 1 bases := by
  have actual := ordinaryPrunedSievedColumn_root_continuous_lower
    even positive lengthPositive aboveHead bases
  have level : ordinaryUnmarkedLevel (log (N : ℝ)) / ((3 / 32 : ℝ) * log (N : ℝ)) =
      (19 / 40 : ℝ) / (3 / 32) := by
    unfold ordinaryUnmarkedLevel
    field_simp [lengthPositive.ne']
  have loss :
      (continuousFirstRejectionMass false
        (ordinaryUnmarkedLevel (log (N : ℝ)) / ((3 / 32 : ℝ) * log (N : ℝ)))
        (ordinaryPrimeVolumeBefore (exp ((3 / 32) * log (N : ℝ))) / (5 / 16)) 1).toReal ≤
      (continuousFirstRejectionMass false ((19 / 40) / (3 / 32)) cutoff 1).toReal := by
    rw [level]
    exact continuousFirstRejectionMass_toReal_mono false ((19 / 40) / (3 / 32))
      cutoffBound (le_refl (1 : ℝ))
      (centralRejectionMass_finite false _ cutoffPositive cutoffAtMostOne)
  refine le_trans ?_ actual
  exact add_le_add
    (mul_le_mul_of_nonneg_right (sub_le_sub_left loss 1) (sieveScale_pos positive).le) le_rfl

/-- Each actual low-mark column is dominated by the reciprocal prime weight
times the continuous Rosser numerator, retaining its physical AP error. -/
theorem centralActualOrdinary_mark_column {N mark : ℕ} {cutoff : ℝ} (even : Even N)
    (positive : 0 < N) (lengthPositive : 0 < log (N : ℝ))
    (aboveHead : (7 : ℝ) < exp ((3 / 32) * log (N : ℝ)))
    (cutoffPositive : 0 < cutoff) (cutoffAtMostOne : cutoff ≤ 1)
    (cutoffBound : cutoff ≤ ordinaryPrimeVolumeBefore (exp ((3 / 32) * log (N : ℝ))) / (5 / 16))
    (membership : mark ∈ ordinaryPrunedLowMarkIndices N) (bases : Finset ℕ) :
    ordinaryPrunedSievedColumn N mark bases ≤
      (centralRosserMarkedNumerator cutoff (centralMarkedLogCoordinate N mark) / ((mark : ℝ) - 1)) *
        sieveScale N +
      |ordinaryRosserAPError N mark bases (ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊)
        .upper (ordinaryMarkedLevel (log (N : ℝ)) mark)| := by
  obtain ⟨prime, above, _⟩ := pilotPrunedLowMark_support membership
  have markLower : (1 : ℝ) < mark := by exact_mod_cast prime.one_lt
  have reciprocalNonnegative : 0 ≤ 1 / ((mark : ℝ) - 1) :=
    div_nonneg zero_le_one (sub_nonneg.mpr markLower.le)
  have densityNonnegative : 0 ≤ ordinaryLocalDensity N mark := by
    unfold ordinaryLocalDensity rootPrimeDensity
    split
    · exact reciprocalNonnegative
    · exact le_rfl
  have densityUpper : ordinaryLocalDensity N mark ≤ 1 / ((mark : ℝ) - 1) := by
    unfold ordinaryLocalDensity rootPrimeDensity
    split
    · exact le_rfl
    · exact reciprocalNonnegative
  have level : ordinaryMarkedLevel (log (N : ℝ)) mark / ((3 / 32 : ℝ) * log (N : ℝ)) =
      ((19 / 40 : ℝ) - centralMarkedLogCoordinate N mark) / (3 / 32) := by
    unfold ordinaryMarkedLevel ordinaryUnmarkedLevel centralMarkedLogCoordinate
    field_simp [lengthPositive.ne']
  have actual := ordinaryPrunedSievedColumn_mark_continuous_upper
    even positive lengthPositive aboveHead prime above bases
  dsimp only at actual
  rw [level] at actual
  have loss := continuousFirstRejectionMass_toReal_mono true
    ((19 / 40 - centralMarkedLogCoordinate N mark) / (3 / 32))
    cutoffBound (le_refl (1 : ℝ))
    (centralRejectionMass_finite true _ cutoffPositive cutoffAtMostOne)
  have numeratorNonnegative := zero_le_one.trans
    (centralRosserMarkedNumerator_atLeastOne cutoff (centralMarkedLogCoordinate N mark))
  have marked : ordinaryLocalDensity N mark *
      (1 + (continuousFirstRejectionMass true
        ((19 / 40 - centralMarkedLogCoordinate N mark) / (3 / 32))
        (ordinaryPrimeVolumeBefore (exp ((3 / 32) * log (N : ℝ))) / (5 / 16)) 1).toReal) ≤
      centralRosserMarkedNumerator cutoff (centralMarkedLogCoordinate N mark) / ((mark : ℝ) - 1) := by
    calc
      _ ≤ ordinaryLocalDensity N mark *
          centralRosserMarkedNumerator cutoff (centralMarkedLogCoordinate N mark) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl loss) densityNonnegative
      _ ≤ (1 / ((mark : ℝ) - 1)) *
          centralRosserMarkedNumerator cutoff (centralMarkedLogCoordinate N mark) :=
        mul_le_mul_of_nonneg_right densityUpper numeratorNonnegative
      _ = _ := by ring
  exact actual.trans (add_le_add (mul_le_mul_of_nonneg_right marked (sieveScale_pos positive).le)
    (le_abs_self _))

#print axioms centralActualOrdinary_root_column
#print axioms centralActualOrdinary_mark_column

end

end UnifiedSievePilot
