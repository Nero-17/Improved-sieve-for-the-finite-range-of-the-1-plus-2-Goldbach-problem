import ChenSections.MiddleRevisedCentralFrequencyGroup

namespace ChenSections.MiddleRevised

open Finset Real Section4Windows SquarefreeCharacters
open scoped BigOperators

noncomputable section

/-- The numerator of the companion coefficient in the frozen short window. -/
def commonFrequencyShortCompanionCoefficient (freeze : ℝ) : ℝ :=
  4 * (1 + 1.5 / (3 / 32 * freeze - 1 / 80)) /
    ((1 - 2 / (3 / 32 * freeze - 1 / 80)) * ((1 - 2 * (31 / 96)) * freeze))

/-- R009 freezes both short-window endpoints and keeps the smaller companion estimate. -/
def commonFrequencyShortBeta (freeze shortMass : ℝ) : ℝ :=
  min 1 (commonFrequencyShortCompanionCoefficient freeze / shortMass)

theorem commonFrequency_short_beta_nonneg {freeze shortMass : ℝ}
    (freezeLower : 90 ≤ freeze) (massPos : 0 < shortMass) :
    0 ≤ commonFrequencyShortBeta freeze shortMass := by
  have left : 2 < 3 / 32 * freeze - 1 / 80 := by linarith
  have leftPos : 0 < 3 / 32 * freeze - 1 / 80 := zero_lt_two.trans left
  have correction : 0 < 1 - 2 / (3 / 32 * freeze - 1 / 80) :=
    sub_pos.mpr ((div_lt_one leftPos).mpr left)
  have right : 0 < (1 - 2 * (31 / 96)) * freeze := by linarith
  unfold commonFrequencyShortBeta commonFrequencyShortCompanionCoefficient
  refine le_min zero_le_one ?_
  exact div_nonneg (div_nonneg (by positivity) (mul_nonneg correction.le right.le)) massPos.le

/-- Apply the frozen companion cap and the independent complete-character diagonal cap. -/
theorem commonFrequency_short_cap_le_frozen {freeze mass actual companion upper modulus : ℝ}
    (massPos : 0 < mass) (modulusPos : 0 < modulus) (upperNonneg : 0 ≤ upper)
    (diagonal : actual ≤ mass)
    (companionBound : 4 * companion ≤ commonFrequencyShortCompanionCoefficient freeze * upper) :
    actual + min (actual * upper / (2 * modulus)) (2 * companion / modulus) ≤
      mass * (1 + commonFrequencyShortBeta freeze mass * upper / (2 * modulus)) := by
  calc
    _ ≤ mass + min (mass * upper / (2 * modulus)) (2 * companion / modulus) :=
      add_le_add diagonal (min_le_min (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right diagonal upperNonneg) (by positivity)) le_rfl)
    _ ≤ mass + commonFrequencyShortBeta freeze mass * (mass * upper / (2 * modulus)) := by
      apply add_le_add le_rfl
      rw [commonFrequencyShortBeta]
      by_cases coarse : 1 ≤ commonFrequencyShortCompanionCoefficient freeze / mass
      · rw [min_eq_left coarse, one_mul]
        exact min_le_left _ _
      · rw [min_eq_right (le_of_not_ge coarse)]
        calc
          _ ≤ 2 * companion / modulus := min_le_right _ _
          _ ≤ (commonFrequencyShortCompanionCoefficient freeze * upper) / (2 * modulus) := by
            have equal : 2 * companion / modulus = 4 * companion / (2 * modulus) := by
              field_simp [modulusPos.ne']
              ring
            rw [equal]
            exact div_le_div_of_nonneg_right companionBound (by positivity)
          _ = _ := by field_simp [massPos.ne', modulusPos.ne']
    _ = _ := by ring

/-- The fixed-group product retains the three actual Mellin columns. -/
def commonFrequencyHighGroupValue {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ))
    (m r : ℕ) [NeZero m] (denominators : Finset ℕ)
    (family : (u : ℕ) → Finset (DirichletCharacter ℂ u)) (coefficient : ℕ → ℝ) (frequency : ℝ) : ℝ :=
  ∑ u ∈ denominators, coefficient u / (m.totient : ℝ) * (∑ χ ∈ family u,
    ∑ ξ : DirichletCharacter ℂ m,
      ‖primeColumn (commonFrequencyShortPrimes N r) (commonFrequencyShortWindow lengthLower).ramp
        frequency (glue m u (ξ, χ))‖ *
      ‖primeColumn (commonFrequencyLongDifferencePrimes N)
        (fun x => (commonFrequencyLongWindow lengthLower).ramp x - (commonFrequencyUpperWindow lengthLower).ramp x)
        frequency (glue m u (ξ, χ))‖ *
      ‖primeColumn ((Finset.range N).filter Nat.Prime)
        (fun x => (commonFrequencyLongWindow lengthLower).ramp x + (commonFrequencyUpperWindow lengthLower).ramp x)
        frequency (glue m u (ξ, χ))‖)

/-- Extract the common last-column bound and take the true frozen short cap in each group. -/
theorem commonFrequency_high_group_with_frozen_cap {N m : ℕ} [NeZero m]
    (lengthLower : 90 ≤ log (N : ℝ)) (mOdd : Odd m) (mCoprimeTwo : Nat.Coprime 2 m) (r : ℕ)
    (modulusBound : (m : ℝ) ≤ 105 * exp (19 / 80 * log (N : ℝ) - 4))
    (denominators : Finset ℕ) {U K freeze shortMass longMass lastCap : ℝ}
    (ordered : commonFrequencyCut (log (N : ℝ)) / sqrt (m : ℝ) ≤ U)
    (K_nonneg : 0 ≤ K) (shortMassPos : 0 < shortMass) (lastCapNonneg : 0 ≤ lastCap)
    (support : ∀ u ∈ denominators,
      commonFrequencyCut (log (N : ℝ)) / sqrt (m : ℝ) < (u : ℝ) ∧ (u : ℝ) ≤ U ∧ Nat.Coprime (2 * m) u)
    (family : (u : ℕ) → Finset (DirichletCharacter ℂ u))
    (primitive : ∀ u ∈ denominators, ∀ χ ∈ family u, χ.IsPrimitive)
    (coefficient : ℕ → ℝ) (coefficientNonneg : ∀ u ∈ denominators, 0 ≤ coefficient u)
    (coefficientBound : ∀ u ∈ denominators, coefficient u ≤ K / (u.totient : ℝ))
    (frequency : ℝ)
    (shortDiagonal : (∑ p ∈ commonFrequencyShortEnergyPrimes N r,
      ((commonFrequencyShortWindow lengthLower).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ shortMass)
    (shortCompanions : 4 * (∑ p ∈ commonFrequencyShortEnergyPrimes N r,
        (sqrt (exp ((1 - 2 * (31 / 96)) * log (N : ℝ))) / sqrt (p : ℝ) - 1)) ≤
      commonFrequencyShortCompanionCoefficient freeze * exp ((1 - 2 * (31 / 96)) * log (N : ℝ)))
    (longDiagonal : (∑ p ∈ commonFrequencyLongDifferencePrimes N,
      ((commonFrequencyLongWindow lengthLower).ramp (log (p : ℝ)) -
        (commonFrequencyUpperWindow lengthLower).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ longMass)
    (lastColumn : ∀ u ∈ denominators, ∀ χ ∈ family u, ∀ ξ : DirichletCharacter ℂ m,
      ‖primeColumn ((Finset.range N).filter Nat.Prime)
        (fun x => (commonFrequencyLongWindow lengthLower).ramp x + (commonFrequencyUpperWindow lengthLower).ramp x)
        frequency (glue m u (ξ, χ))‖ ≤ lastCap) :
    commonFrequencyHighGroupValue lengthLower m r denominators family coefficient frequency ≤
      lastCap * sqrt (shortMass * (∑ u ∈ denominators,
        coefficient u * (u.totient : ℝ) * (1 + commonFrequencyShortBeta freeze shortMass *
          exp ((1 - 2 * (31 / 96)) * log (N : ℝ)) / (2 * ((m * u : ℕ) : ℝ))))) *
        sqrt (2 * K * U * longMass) := by
  classical
  let short (u : ℕ) (χ : DirichletCharacter ℂ u) (ξ : DirichletCharacter ℂ m) :=
    ‖primeColumn (commonFrequencyShortPrimes N r) (commonFrequencyShortWindow lengthLower).ramp
      frequency (glue m u (ξ, χ))‖
  let long (u : ℕ) (χ : DirichletCharacter ℂ u) (ξ : DirichletCharacter ℂ m) :=
    ‖primeColumn (commonFrequencyLongDifferencePrimes N)
      (fun x => (commonFrequencyLongWindow lengthLower).ramp x - (commonFrequencyUpperWindow lengthLower).ramp x)
      frequency (glue m u (ξ, χ))‖
  let last (u : ℕ) (χ : DirichletCharacter ℂ u) (ξ : DirichletCharacter ℂ m) :=
    ‖primeColumn ((Finset.range N).filter Nat.Prime)
      (fun x => (commonFrequencyLongWindow lengthLower).ramp x + (commonFrequencyUpperWindow lengthLower).ramp x)
      frequency (glue m u (ξ, χ))‖
  let actualShortMass := ∑ p ∈ commonFrequencyShortEnergyPrimes N r,
    ((commonFrequencyShortWindow lengthLower).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)
  let actualLongMass := ∑ p ∈ commonFrequencyLongDifferencePrimes N,
    ((commonFrequencyLongWindow lengthLower).ramp (log (p : ℝ)) -
      (commonFrequencyUpperWindow lengthLower).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)
  let top := exp ((1 - 2 * (31 / 96)) * log (N : ℝ))
  let companion := ∑ p ∈ commonFrequencyShortEnergyPrimes N r, (sqrt top / sqrt (p : ℝ) - 1)
  let actualCap (u : ℕ) := actualShortMass + min (actualShortMass * top / (2 * ((m * u : ℕ) : ℝ)))
    (2 * companion / ((m * u : ℕ) : ℝ))
  let massFactor (u : ℕ) := 1 + commonFrequencyShortBeta freeze shortMass * top / (2 * ((m * u : ℕ) : ℝ))
  have cutPos : 0 < commonFrequencyCut (log (N : ℝ)) := by unfold commonFrequencyCut; positivity
  have mPos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have gatePos := div_pos cutPos (sqrt_pos.mpr mPos)
  have upperNonneg : 0 ≤ U := gatePos.le.trans ordered
  have shortBound : (∑ u ∈ denominators, coefficient u * (u.totient : ℝ) * actualCap u) ≤
      shortMass * (∑ u ∈ denominators, coefficient u * (u.totient : ℝ) * massFactor u) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u member
    have modulusPos : (0 : ℝ) < ((m * u : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos m) (Nat.cast_pos.mp (gatePos.trans (support u member).1)))
    have cap := commonFrequency_short_cap_le_frozen shortMassPos modulusPos (exp_pos _).le
      shortDiagonal shortCompanions
    calc
      _ ≤ coefficient u * (u.totient : ℝ) * (shortMass * massFactor u) :=
        mul_le_mul_of_nonneg_left cap (mul_nonneg (coefficientNonneg u member) (Nat.cast_nonneg _))
      _ = _ := by ring
  have longBound : 2 * K * U * actualLongMass ≤ 2 * K * U * longMass :=
    mul_le_mul_of_nonneg_left longDiagonal (by positivity)
  have original := commonFrequency_high_group_bilinear lengthLower mOdd mCoprimeTwo r modulusBound denominators
    ordered K_nonneg support family primitive coefficient coefficientNonneg coefficientBound frequency
  change _ ≤ lastCap * sqrt (shortMass * (∑ u ∈ denominators, coefficient u * (u.totient : ℝ) * massFactor u)) * _
  calc
    _ ≤ lastCap * (∑ u ∈ denominators, coefficient u / (m.totient : ℝ) *
          (∑ χ ∈ family u, ∑ ξ : DirichletCharacter ℂ m, short u χ ξ * long u χ ξ)) := by
      unfold commonFrequencyHighGroupValue
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u member
      rw [mul_left_comm lastCap]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (coefficientNonneg u member) (Nat.cast_nonneg _))
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro χ χMember
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro ξ _
      change short u χ ξ * long u χ ξ * last u χ ξ ≤ _
      rw [mul_comm lastCap]
      exact mul_le_mul_of_nonneg_left (lastColumn u member χ χMember ξ) (by positivity)
    _ ≤ lastCap * (sqrt (∑ u ∈ denominators, coefficient u * (u.totient : ℝ) * actualCap u) *
          sqrt (2 * K * U * actualLongMass)) := mul_le_mul_of_nonneg_left original lastCapNonneg
    _ ≤ _ := by
      rw [mul_assoc lastCap]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (sqrt_le_sqrt shortBound) (sqrt_le_sqrt longBound)
        (sqrt_nonneg _) (sqrt_nonneg _)) lastCapNonneg

/-- Weighted Cauchy--Schwarz across the remaining head and tail indices. -/
theorem commonFrequency_outer_cauchy {ι : Type*} (groups : Finset ι)
    (weight short long value : ι → ℝ) {lastCap : ℝ} (lastCapNonneg : 0 ≤ lastCap)
    (weightNonneg : ∀ group ∈ groups, 0 ≤ weight group)
    (shortNonneg : ∀ group ∈ groups, 0 ≤ short group) (longNonneg : ∀ group ∈ groups, 0 ≤ long group)
    (groupBound : ∀ group ∈ groups, value group ≤ lastCap * sqrt (short group) * sqrt (long group)) :
    (∑ group ∈ groups, weight group * value group) ≤
      lastCap * sqrt (∑ group ∈ groups, weight group * short group) *
        sqrt (∑ group ∈ groups, weight group * long group) := by
  let magnitude (group : ι) := weight group * sqrt (short group) * sqrt (long group)
  have shortSumNonneg : 0 ≤ ∑ group ∈ groups, weight group * short group :=
    Finset.sum_nonneg (fun group member => mul_nonneg (weightNonneg group member) (shortNonneg group member))
  have cauchy : (∑ group ∈ groups, magnitude group) ≤
      sqrt (∑ group ∈ groups, weight group * short group) *
        sqrt (∑ group ∈ groups, weight group * long group) := by
    rw [← sqrt_mul shortSumNonneg]
    apply Real.le_sqrt_of_sq_le
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun group member => mul_nonneg (weightNonneg group member) (shortNonneg group member)
    · exact fun group member => mul_nonneg (weightNonneg group member) (longNonneg group member)
    · intro group member
      dsimp [magnitude]
      rw [mul_pow, mul_pow, sq_sqrt (shortNonneg group member), sq_sqrt (longNonneg group member)]
      exact le_of_eq (by ring)
  calc
    _ ≤ ∑ group ∈ groups, weight group * (lastCap * sqrt (short group) * sqrt (long group)) :=
      Finset.sum_le_sum (fun group member => mul_le_mul_of_nonneg_left (groupBound group member)
        (weightNonneg group member))
    _ = lastCap * ∑ group ∈ groups, magnitude group := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by unfold magnitude; ring)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cauchy lastCapNonneg

#print axioms commonFrequency_short_cap_le_frozen
#print axioms commonFrequency_high_group_with_frozen_cap
#print axioms commonFrequency_outer_cauchy

end

end ChenSections.MiddleRevised
