import SprintCentralOrdinaryPairAnalytic

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped BigOperators Classical

noncomputable section

/-- The true high marked Selberg column has its full retained principal
part and the two squarefree conductor moments used by the chord ledger. -/
theorem sprintCentralPrunedVirtualColumn_price_GRH [GeneralizedRiemannHypothesis] {N mark : ℕ}
    (lengthLower : 90 ≤ log (N : ℝ))
    (markPrime : mark.Prime) (markActive : ¬ mark ∣ N)
    (markHigh : exp ((21 / 80 : ℝ) * log (N : ℝ)) < (mark : ℝ))
    (bases : Finset ℕ) (basesPrime : ∀ p ∈ bases, p.Prime) (secondary : 2 + (4 / 5 : ℝ) * (log (N : ℝ)) ^ 2 + (bases.card : ℝ) * log (N : ℝ) / 4 ≤
      sqrt (N : ℝ) / 16)
    (basesSupport : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ ordinaryMarkedSquareRadius (log (N : ℝ)) mark → p ∈ bases)
    (headValid : (5 : ℝ) ≤ exp ((3 / 32 : ℝ) * log (N : ℝ)))
    (radiusFive : 5 ≤ ordinaryMarkedSquareRadius (log (N : ℝ)) mark)
    (radiusLarge : 1 < ordinaryMarkedSquareRadius (log (N : ℝ)) mark) :
    let radius := ordinaryMarkedSquareRadius (log (N : ℝ)) mark
    let ceiling := exp ((3 / 32 : ℝ) * log (N : ℝ))
    let support := sprintChordSquareSupport radius ceiling
    let mass := ∑ m ∈ support, sprintChordSquareCoefficient radius m * sprintChordSquareFactor m
    let logMoment := ∑ m ∈ support, sprintChordSquareCoefficient radius m * sprintChordSquareFactor m * log (m : ℝ)
    sprintChordPrunedVirtualColumn N mark bases (sprintChordOmittedSquarePrimes N) *
        sprintChordSquareNormalizer radius ceiling ^ 2 ≤
      (sprintChordSquareNormalizer radius ceiling - mass / radius) *
        (ordinaryHighActiveHeadVolume N * ((N : ℝ) / 6 / (mark.totient : ℝ))) +
      ((3 / 2 : ℝ) * sqrt (N : ℝ) * (50 / 193)) * mass *
        (mass * (log (mark : ℝ) + log 15 / 2) + 2 * logMoment) := by
  dsimp only
  let radius := ordinaryMarkedSquareRadius (log (N : ℝ)) mark
  let ceiling := exp ((3 / 32 : ℝ) * log (N : ℝ))
  let support := sprintChordSquareSupport radius ceiling
  let coefficient := sprintChordSquareCoefficient radius
  let mass := ∑ m ∈ support, coefficient m * sprintChordSquareFactor m
  let logMoment := ∑ m ∈ support, coefficient m * sprintChordSquareFactor m * log (m : ℝ)
  let principal := ordinaryHighActiveHeadVolume N * ((N : ℝ) / 6 / (mark.totient : ℝ))
  let scale := (3 / 2 : ℝ) * sqrt (N : ℝ) * (50 / 193)
  let base := log (mark : ℝ) + log 15 / 2
  let diagonal (m n : ℕ) := if m = n then sprintChordSquareFactor m * principal else 0
  let charge (m n : ℕ) := sprintChordPairPhysical N mark bases m.primeFactors n.primeFactors - diagonal m n
  have coefficientNonnegative : ∀ m ∈ support, 0 ≤ coefficient m :=
    fun m hm => sprintChordSquareCoefficient_nonneg (zero_lt_one.trans radiusLarge) hm
  have pairBound (m : ℕ) (hm : m ∈ support) (n : ℕ) (hn : n ∈ support) :
      charge m n ≤ sprintChordSquareFactor m * sprintChordSquareFactor n *
        (scale * base + scale * (log (m : ℝ) + log (n : ℝ))) := by
    have estimate := sprintCentralOrdinaryPairPhysical_price_GRH lengthLower markPrime markActive markHigh
      bases basesPrime secondary basesSupport radiusFive headValid hm hn
    have diagonalEq : (if m = n then sprintChordSquareFactor m * ordinaryHighActiveHeadVolume N *
        ((N : ℝ) / 6 / (mark.totient : ℝ)) else 0) = diagonal m n := by
      by_cases same : m = n <;> simp [diagonal, same, principal, mul_assoc]
    rw [diagonalEq] at estimate
    exact (sub_le_iff_le_add.mpr (estimate.trans_eq (by rw [add_comm]))).trans_eq (by unfold scale base; ring)
  have errorBound := sprintChord_pairConductor_le support coefficient sprintChordSquareFactor charge
    (scale * base) scale coefficientNonnegative pairBound
  have expansion := sprintChordPrunedVirtualColumn_eq_sumPairs bases radiusLarge
  have leading : ∑ m ∈ support, ∑ n ∈ support, coefficient m * coefficient n * diagonal m n =
      (∑ m ∈ support, sprintChordSquareFactor m * coefficient m ^ 2) * principal := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.sum_eq_single m]
    · simp only [diagonal, ite_true]
      ring
    · intro n _ different
      simp [diagonal, different.symm]
    · exact fun absent => False.elim (absent hm)
  have termSplit (m n : ℕ) : coefficient m * coefficient n *
      sprintChordPairPhysical N mark bases m.primeFactors n.primeFactors =
        coefficient m * coefficient n * diagonal m n + coefficient m * coefficient n * charge m n := by
    unfold charge
    ring
  have massIdentity : mass / radius = (1 / radius) * ∑ m ∈ support, (1 - sprintChordSquareFactor m * (1 / radius)) := by
    unfold mass
    have each (m : ℕ) (hm : m ∈ support) : coefficient m * sprintChordSquareFactor m =
        1 - sprintChordSquareFactor m * (1 / radius) := by
      have nonzero := (sprintChordSquareFactor_pos (Finset.mem_filter.mp hm).2.2.1).ne'
      unfold coefficient sprintChordSquareCoefficient
      field_simp [nonzero] <;> ring
    rw [show (∑ m ∈ support, coefficient m * sprintChordSquareFactor m) =
      ∑ m ∈ support, (1 - sprintChordSquareFactor m * (1 / radius)) from Finset.sum_congr rfl each]
    ring
  have mainBound : (∑ m ∈ support, sprintChordSquareFactor m * coefficient m ^ 2) =
      sprintChordSquareNormalizer radius ceiling - mass / radius := by
    rw [massIdentity]
    exact sprintChord_actual_diagonal radius ceiling
  change sprintChordPrunedVirtualColumn N mark bases (sprintChordOmittedSquarePrimes N) *
      sprintChordSquareNormalizer radius ceiling ^ 2 ≤
    (sprintChordSquareNormalizer radius ceiling - mass / radius) * principal + scale * mass * (mass * base + 2 * logMoment)
  rw [expansion]
  change (∑ m ∈ support, ∑ n ∈ support, coefficient m * coefficient n *
      sprintChordPairPhysical N mark bases m.primeFactors n.primeFactors) ≤ _
  simp_rw [termSplit, Finset.sum_add_distrib]
  rw [leading, mainBound]
  apply add_le_add_right
  exact errorBound.trans_eq (by unfold mass logMoment; ring)

private theorem tailChord_absorption_bound {length mass base logMoment : ℝ} {mark : ℕ}
    (lengthPositive : 0 < length) (markLarge : 1 < mark)
    (massNonnegative : 0 ≤ mass) (baseNonnegative : 0 ≤ base) (momentNonnegative : 0 ≤ logMoment) :
    let radius := ordinaryMarkedSquareRadius length mark
    (3 / 2 : ℝ) * exp (length / 2) * mass * (mass * base + 2 * logMoment) ≤
      (3 / 8 : ℝ) * (exp length / 6 / ((mark : ℝ) - 1)) * (mass / radius) *
        (24 * ((146 / 100 : ℝ) ^ 2 / length) * (mass / radius * base + 2 * (logMoment / radius))) := by
  dsimp only
  let radius := ordinaryMarkedSquareRadius length mark
  have markPositive : 0 < mark := (by decide : 0 < 1).trans markLarge
  have markRealPositive : (0 : ℝ) < mark := Nat.cast_pos.mpr markPositive
  have markerDenominator : 0 < (mark : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast markLarge)
  have radiusPositive : 0 < radius := by
    unfold radius ordinaryMarkedSquareRadius
    exact div_pos (mul_pos (by norm_num) (exp_pos _)) (sqrt_pos.mpr (mul_pos lengthPositive markRealPositive))
  have factor := sprintChordRadius_square lengthPositive markPositive
  change (mark : ℝ) * radius ^ 2 = (146 / 100 : ℝ) ^ 2 * exp (length / 2) / length at factor
  have factorRearranged : (146 / 100 : ℝ) ^ 2 / length = (mark : ℝ) * radius ^ 2 / exp (length / 2) := by
    apply (eq_div_iff (exp_pos _).ne').mpr
    rw [factor]
    ring
  have expSquare : exp length = exp (length / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have ratio : 1 ≤ (mark : ℝ) / ((mark : ℝ) - 1) :=
    (le_div_iff₀ markerDenominator).mpr (by linarith)
  have chargeNonnegative : 0 ≤ (3 / 2 : ℝ) * exp (length / 2) * mass * (mass * base + 2 * logMoment) := by
    positivity
  change (3 / 2 : ℝ) * exp (length / 2) * mass * (mass * base + 2 * logMoment) ≤
    (3 / 8 : ℝ) * (exp length / 6 / ((mark : ℝ) - 1)) * (mass / radius) *
      (24 * ((146 / 100 : ℝ) ^ 2 / length) * (mass / radius * base + 2 * (logMoment / radius)))
  calc
    _ ≤ ((mark : ℝ) / ((mark : ℝ) - 1)) *
        ((3 / 2 : ℝ) * exp (length / 2) * mass * (mass * base + 2 * logMoment)) :=
      le_mul_of_one_le_left chargeNonnegative ratio
    _ = _ := by
      rw [expSquare, factorRearranged]
      field_simp [markerDenominator.ne', radiusPositive.ne', (exp_pos _).ne'] <;> ring

private theorem tailActiveHead_lower (N : ℕ) : (3 / 8 : ℝ) ≤ ordinaryHighActiveHeadVolume N := by
  by_cases three : 3 ∣ N <;> by_cases five : 5 ∣ N <;>
    norm_num [ordinaryHighActiveHeadVolume, Finset.filter_insert, Finset.filter_singleton, three, five]

/-- A directed absorption bound retains the indicated fraction of the
physical Selberg diagonal in the true marked and virtually projected sum. -/
theorem sprintCentralPrunedVirtualColumn_retained_GRH [GeneralizedRiemannHypothesis] {N mark : ℕ}
    (lengthLower : 90 ≤ log (N : ℝ))
    (markPrime : mark.Prime) (markActive : ¬ mark ∣ N)
    (markHigh : exp ((21 / 80 : ℝ) * log (N : ℝ)) < (mark : ℝ))
    (bases : Finset ℕ) (basesPrime : ∀ p ∈ bases, p.Prime) (secondary : 2 + (4 / 5 : ℝ) * (log (N : ℝ)) ^ 2 + (bases.card : ℝ) * log (N : ℝ) / 4 ≤
      sqrt (N : ℝ) / 16)
    (basesSupport : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ ordinaryMarkedSquareRadius (log (N : ℝ)) mark → p ∈ bases)
    (headValid : (5 : ℝ) ≤ exp ((3 / 32 : ℝ) * log (N : ℝ)))
    (radiusFive : 5 ≤ ordinaryMarkedSquareRadius (log (N : ℝ)) mark)
    (radiusLarge : 1 < ordinaryMarkedSquareRadius (log (N : ℝ)) mark) (retained : ℝ) :
    let length := log (N : ℝ)
    let radius := ordinaryMarkedSquareRadius length mark
    let ceiling := exp ((3 / 32 : ℝ) * length)
    let support := sprintChordSquareSupport radius ceiling
    let mass := ∑ m ∈ support, sprintChordSquareCoefficient radius m * sprintChordSquareFactor m
    let logMoment := ∑ m ∈ support, sprintChordSquareCoefficient radius m * sprintChordSquareFactor m * log (m : ℝ)
    24 * ((146 / 100 : ℝ) ^ 2 / length) * (50 / 193) *
        (mass / radius * (log (mark : ℝ) + log 15 / 2) + 2 * (logMoment / radius)) ≤ 1 - retained →
    sprintChordPrunedVirtualColumn N mark bases (sprintChordOmittedSquarePrimes N) ≤
      (ordinaryHighActiveHeadVolume N * ((N : ℝ) / 6 / ((mark : ℝ) - 1))) *
        (1 / sprintChordSquareNormalizer radius ceiling -
          retained * ((mass / radius) / sprintChordSquareNormalizer radius ceiling ^ 2)) := by
  dsimp only
  intro retainedRate
  let length := log (N : ℝ)
  let radius := ordinaryMarkedSquareRadius length mark
  let ceiling := exp ((3 / 32 : ℝ) * length)
  let support := sprintChordSquareSupport radius ceiling
  let mass := ∑ m ∈ support, sprintChordSquareCoefficient radius m * sprintChordSquareFactor m
  let logMoment := ∑ m ∈ support, sprintChordSquareCoefficient radius m * sprintChordSquareFactor m * log (m : ℝ)
  let principal := ordinaryHighActiveHeadVolume N * ((N : ℝ) / 6 / ((mark : ℝ) - 1))
  let base := log (mark : ℝ) + log 15 / 2
  let scale := (3 / 2 : ℝ) * sqrt (N : ℝ) * (50 / 193)
  let normalizer := sprintChordSquareNormalizer radius ceiling
  have lengthPositive : 0 < length := by unfold length; linarith only [lengthLower]
  have radiusPositive : 0 < radius := zero_lt_one.trans radiusLarge
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthLower)
  have markDenominator : 0 < (mark : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast markPrime.one_lt)
  have factorNonnegative (m : ℕ) (member : m ∈ support) :
      0 ≤ sprintChordSquareCoefficient radius m * sprintChordSquareFactor m :=
    mul_nonneg (sprintChordSquareCoefficient_nonneg radiusPositive member)
      (sprintChordSquareFactor_pos (Finset.mem_filter.mp member).2.2.1).le
  have massNonnegative : 0 ≤ mass := Finset.sum_nonneg factorNonnegative
  have logMomentNonnegative : 0 ≤ logMoment := Finset.sum_nonneg (fun m hm =>
    mul_nonneg (factorNonnegative m hm) (Real.log_natCast_nonneg m))
  have baseNonnegative : 0 ≤ base := add_nonneg (Real.log_natCast_nonneg mark)
    (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
  have normalizerPositive : 0 < normalizer := sprintChordSquareNormalizer_pos radiusLarge
  have principalBound : (3 / 8 : ℝ) * ((N : ℝ) / 6 / ((mark : ℝ) - 1)) ≤ principal :=
    mul_le_mul_of_nonneg_right (tailActiveHead_lower N)
      (div_nonneg (by positivity) markDenominator.le)
  have principalNonnegative : 0 ≤ principal := (by positivity :
    0 ≤ (3 / 8 : ℝ) * ((N : ℝ) / 6 / ((mark : ℝ) - 1))).trans principalBound
  have expLength : exp length = (N : ℝ) := Real.exp_log (Nat.cast_pos.mpr numberPositive)
  have expHalf : exp (length / 2) = sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Nat.cast_pos.mpr numberPositive)]
    congr 1
    unfold length
    ring
  let absorption := 24 * ((146 / 100 : ℝ) ^ 2 / length) * (50 / 193) *
    (mass / radius * base + 2 * (logMoment / radius))
  have absorptionNonnegative : 0 ≤ absorption := by unfold absorption; positivity
  have kept : absorption ≤ 1 - retained := retainedRate
  have analytical := tailChord_absorption_bound (base := (50 / 193 : ℝ) * base)
    (logMoment := (50 / 193 : ℝ) * logMoment) lengthPositive markPrime.one_lt massNonnegative
    (mul_nonneg (by norm_num) baseNonnegative) (mul_nonneg (by norm_num) logMomentNonnegative)
  rw [expLength, expHalf] at analytical
  have absorbed : scale * mass * (mass * base + 2 * logMoment) ≤ principal * (mass / radius) * (1 - retained) := by
    calc
      _ ≤ (3 / 8 : ℝ) * ((N : ℝ) / 6 / ((mark : ℝ) - 1)) * (mass / radius) * absorption := by
        exact (le_of_eq (by unfold scale; ring)).trans
          (analytical.trans_eq (by unfold absorption; ring))
      _ ≤ principal * (mass / radius) * absorption :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right principalBound
          (div_nonneg massNonnegative radiusPositive.le)) absorptionNonnegative
      _ ≤ _ := mul_le_mul_of_nonneg_left kept
        (mul_nonneg principalNonnegative (div_nonneg massNonnegative radiusPositive.le))
  have raw := sprintCentralPrunedVirtualColumn_price_GRH lengthLower markPrime markActive markHigh
    bases basesPrime secondary basesSupport headValid radiusFive radiusLarge
  dsimp only at raw
  rw [Nat.totient_prime markPrime, Nat.cast_sub markPrime.one_lt.le, Nat.cast_one] at raw
  change sprintChordPrunedVirtualColumn N mark bases (sprintChordOmittedSquarePrimes N) ≤
    principal * (1 / normalizer - retained * (mass / radius / normalizer ^ 2))
  have rearranged : principal * (1 / normalizer - retained * (mass / radius / normalizer ^ 2)) =
      (principal * (normalizer - retained * (mass / radius))) / normalizer ^ 2 := by
    field_simp [normalizerPositive.ne'] <;> ring
  rw [rearranged]
  apply (le_div_iff₀ (pow_pos normalizerPositive 2)).mpr
  calc
    _ ≤ (normalizer - mass / radius) * principal + scale * mass * (mass * base + 2 * logMoment) := raw
    _ ≤ (normalizer - mass / radius) * principal + principal * (mass / radius) * (1 - retained) :=
      add_le_add_right absorbed _
    _ = _ := by ring

#print axioms sprintCentralPrunedVirtualColumn_price_GRH
#print axioms sprintCentralPrunedVirtualColumn_retained_GRH

end

end UnifiedSievePilot
