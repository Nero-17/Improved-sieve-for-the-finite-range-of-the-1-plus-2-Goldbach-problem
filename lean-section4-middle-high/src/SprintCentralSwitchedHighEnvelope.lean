import SprintCentralSieveCompanions
import SprintTailSwitchedLegacyHighEnvelope

namespace ChenSections.MiddleRevised

open Finset Real Section4Windows SquarefreeCharacters PrimitiveCharacters
open scoped Classical
open private commonFrequency_odd_of_coprime_head from ChenSections.MiddleRevisedCentralFrequencyActualGroup

noncomputable section

private theorem centralSwitched_high_group_le [GeneralizedRiemannHypothesis]
    {N head r j v : ℕ} {freeze shortMass longMass lastCap : ℝ}
    (lengthLower : 90 ≤ log (N : ℝ))
    (freezeLower : 90 ≤ freeze) (anchor : freeze ≤ log (N : ℝ)) (headDvd : head ∣ 105)
    (rMem : r ∈ upperSwitchSelbergIndices N (upperSwitchSelbergLevel (log (N : ℝ))))
    (jMem : j ∈ commonFrequencyHighColumns N (log (N : ℝ)))
    (vMem : v ∈ commonFrequencyHighVSet N (log (N : ℝ)) head r j)
    (shortMassPos : 0 < shortMass) (lastCapNonneg : 0 ≤ lastCap) (frequency : ℝ)
    (shortDiagonal : (∑ p ∈ commonFrequencyShortEnergyPrimes N r,
      ((commonFrequencyShortWindow lengthLower).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ shortMass)
    (longDiagonal : (∑ p ∈ commonFrequencyLongDifferencePrimes N,
      ((commonFrequencyLongWindow lengthLower).ramp (log (p : ℝ)) -
        (commonFrequencyUpperWindow lengthLower).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ longMass)
    (lastColumn : ∀ {q : ℕ}, 0 < q → (q : ℝ) ≤ 105 * upperSwitchSelbergLevel (log (N : ℝ)) ^ 2 →
      ∀ χ : DirichletCharacter ℂ q, 1 < χ.conductor →
        ‖primeColumn ((Finset.range N).filter Nat.Prime)
          (fun x => (commonFrequencyLongWindow lengthLower).ramp x + (commonFrequencyUpperWindow lengthLower).ramp x)
          frequency χ‖ ≤ lastCap) :
    let length := log (N : ℝ)
    let R := upperSwitchSelbergLevel length
    let U := commonFrequencyGroupWidth R r j
    let beta := commonFrequencyShortBeta freeze shortMass
    commonFrequencyActualHighGroupValue lengthLower head r j v frequency ≤
      lastCap * sqrt (shortMass * (∑ u ∈ commonFrequencyHighUSet N length head r j v,
        commonFrequencySelbergC u * (1 + commonFrequencyHighShortTop length * beta /
          (2 * ((head : ℝ) * j * v * u))))) * sqrt (longMass * (2 * commonFrequencyHighK length * U)) := by
  intro length R U beta
  let m := head * j * v
  let uSet := commonFrequencyHighUSet N length head r j v
  obtain ⟨mPos, modulusBound, lowerMinimum, lowerWidth⟩ := commonFrequency_highV_bounds headDvd rMem jMem vMem
  have jCoprime := (mem_commonFrequencyCoprimePrefix.mp (mem_filter.mp jMem).1).2.2
  have vIndexed := (mem_filter.mp vMem).1
  have vCoprime := (Nat.coprime_mul_iff_right.mp (mem_upperSwitchSelbergIndices.mp vIndexed).2.2.2).1
  have mOdd : Odd m := (((by decide : Odd (105 : ℕ)).of_dvd_nat headDvd).mul
    (commonFrequency_odd_of_coprime_head jCoprime)).mul (commonFrequency_odd_of_coprime_head vCoprime)
  have mCoprime : (2 : ℕ).Coprime m := (by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr (by
    rintro ⟨k, equal⟩
    obtain ⟨l, odd⟩ := mOdd
    omega)
  let : NeZero m := ⟨mPos.ne'⟩
  have support (u : ℕ) (uMem : u ∈ uSet) :
      commonFrequencyCut length / sqrt (m : ℝ) < (u : ℝ) ∧ (u : ℝ) ≤ U ∧ (2 * m).Coprime u :=
    (mem_filter.mp uMem).2
  have primitive (u : ℕ) (_ : u ∈ uSet) (χ : DirichletCharacter ℂ u) (member : χ ∈ primitiveFamily u) : χ.IsPrimitive :=
    (mem_filter.mp member).2
  have companions := sprintCentralSwitched_actual_short_companions_le freezeLower anchor r
  have lastBound (u : ℕ) (uMem : u ∈ uSet) (χ : DirichletCharacter ℂ u) (member : χ ∈ primitiveFamily u)
      (ξ : DirichletCharacter ℂ m) :
      ‖primeColumn ((Finset.range N).filter Nat.Prime)
        (fun x => (commonFrequencyLongWindow lengthLower).ramp x + (commonFrequencyUpperWindow lengthLower).ramp x)
        frequency (glue m u (ξ, χ))‖ ≤ lastCap := by
    have uGreater : (1 : ℝ) < u := (by norm_num : (1 : ℝ) < 9000).trans
      (((commonFrequency_minimumConductor_gt lengthLower).trans_le lowerMinimum).trans (support u uMem).1)
    have uLower : 1 < u := by exact_mod_cast uGreater
    have uPos : 0 < u := zero_lt_one.trans uLower
    let : NeZero u := ⟨uPos.ne'⟩
    have coprime := (Nat.coprime_mul_iff_left.mp (support u uMem).2.2).2
    have conductor : 1 < (glue m u (ξ, χ)).conductor := by
      rw [conductor_glue coprime, (primitive u uMem χ member : χ.conductor = u)]
      exact uLower.trans_le (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ξ.conductor_ne_zero))
    have rPos : 0 < r := (mem_upperSwitchSelbergIndices.mp rMem).1
    have jPos := (mem_commonFrequencyCoprimePrefix.mp (mem_filter.mp jMem).1).1
    have denominatorPos : (0 : ℝ) < (r : ℝ) * j := mul_pos (Nat.cast_pos.mpr rPos) (Nat.cast_pos.mpr jPos)
    have uLevel : ((r * j * u : ℕ) : ℝ) ≤ R := by
      simpa only [Nat.cast_mul, mul_comm (u : ℝ)] using (le_div_iff₀ denominatorPos).mp (support u uMem).2.1
    have vLevel : ((r * j * v : ℕ) : ℝ) ≤ R := by
      simpa only [Nat.cast_mul, mul_comm (v : ℝ)] using (le_div_iff₀ denominatorPos).mp (mem_filter.mp vMem).2.1
    have headLe := Nat.le_of_dvd (by decide : 0 < (105 : ℕ)) headDvd
    have headRLe : head ≤ 105 * r := headLe.trans (Nat.le_mul_of_pos_right 105 rPos)
    have smallModulus : m * u ≤ 105 * r * j * u * v := by
      calc
        _ = head * (j * u * v) := by dsimp [m]; ring
        _ ≤ (105 * r) * (j * u * v) := Nat.mul_le_mul_right _ headRLe
        _ = _ := by ring
    exact lastColumn (Nat.mul_pos mPos uPos) ((Nat.cast_le.mpr smallModulus).trans
      (commonFrequency_physical_modulus_le (Nat.mul_pos rPos jPos) uLevel vLevel)) (glue m u (ξ, χ)) conductor
  have KNonneg : 0 ≤ commonFrequencyHighK length := by unfold commonFrequencyHighK upperSwitchSelbergLevel; positivity
  have grouped := commonFrequency_high_group_with_frozen_cap lengthLower mOdd mCoprime r modulusBound uSet lowerWidth.le
    (K := commonFrequencyHighK length) KNonneg shortMassPos lastCapNonneg
    support primitiveFamily primitive upperSwitchSelbergWeight (fun u _ => upperSwitchSelbergWeight_nonneg u)
    (fun u uMem => commonFrequency_selbergWeight_totient_cap (mem_filter.mp uMem).1)
    frequency shortDiagonal companions longDiagonal lastBound
  unfold commonFrequencyActualHighGroupValue
  rw [dite_eq_left mPos]
  refine grouped.trans_eq ?_
  simp only [commonFrequencySelbergC, commonFrequencyHighShortTop, m, Nat.cast_mul, beta, uSet, U, R, length,
    mul_comm (commonFrequencyShortBeta freeze shortMass) (exp ((1 - 2 * (31 / 96)) * log (N : ℝ))),
    mul_comm (2 * commonFrequencyHighK (log (N : ℝ)) * commonFrequencyGroupWidth (upperSwitchSelbergLevel (log (N : ℝ))) r j) longMass]

private theorem centralSwitched_high_group_total_le [GeneralizedRiemannHypothesis]
    {N : ℕ} {freeze shortMass longMass lastCap : ℝ}
    (lengthLower : 90 ≤ log (N : ℝ))
    (freezeLower : 90 ≤ freeze) (anchor : freeze ≤ log (N : ℝ))
    (shortMassPos : 0 < shortMass) (lastCapNonneg : 0 ≤ lastCap) (frequency : ℝ)
    (shortDiagonal : ∀ r ∈ upperSwitchSelbergIndices N (upperSwitchSelbergLevel (log (N : ℝ))),
      (∑ p ∈ commonFrequencyShortEnergyPrimes N r,
        ((commonFrequencyShortWindow lengthLower).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ shortMass)
    (longDiagonal : (∑ p ∈ commonFrequencyLongDifferencePrimes N,
      ((commonFrequencyLongWindow lengthLower).ramp (log (p : ℝ)) -
        (commonFrequencyUpperWindow lengthLower).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ longMass)
    (lastColumn : ∀ {q : ℕ}, 0 < q → (q : ℝ) ≤ 105 * upperSwitchSelbergLevel (log (N : ℝ)) ^ 2 →
      ∀ χ : DirichletCharacter ℂ q, 1 < χ.conductor →
        ‖primeColumn ((Finset.range N).filter Nat.Prime)
          (fun x => (commonFrequencyLongWindow lengthLower).ramp x + (commonFrequencyUpperWindow lengthLower).ramp x)
          frequency χ‖ ≤ lastCap) :
    let length := log (N : ℝ)
    let R := upperSwitchSelbergLevel length
    let harmonic := commonFrequencyHarmonicUpper R
    let beta := commonFrequencyShortBeta freeze shortMass
    let groups := commonFrequencyHighGroups N length
    let lengthTerm := commonFrequencyConductorLength R harmonic (commonFrequencyHighShortTop length) beta
      (commonFrequencyConductorLogWidth length) (commonFrequencyMinimumConductor length)
    upperSwitchSelbergLargeCorrection N 7 * (∑ group ∈ groups, commonFrequencyHighGroupWeight N group *
      commonFrequencyActualHighGroupValue lengthLower (commonFrequencyHeadModulus group.1) group.2.1 group.2.2.1 group.2.2.2 frequency) ≤
      R ^ 2 * exp (commonFrequencyConductorTau * length) *
        sqrt (2 * commonFrequencyHighK length * commonFrequencyConductorA R harmonic *
          (commonFrequencyConductorB R harmonic + (17 / 225) * lengthTerm)) *
        (lastCap * sqrt (shortMass * longMass)) := by
  intro length R harmonic beta groups lengthTerm
  let heads := upperSwitchSelbergHeadPrimes.powerset
  let headMass := ∑ selected ∈ heads, commonFrequencyHeadWeight N selected
  let headReciprocal := ∑ selected ∈ heads, commonFrequencyHeadWeight N selected / (commonFrequencyHeadModulus selected : ℝ)
  have RPos : 0 < R := exp_pos _
  have harmonicNonneg : 0 ≤ harmonic := (commonFrequency_coprimeHarmonic_nonneg N R).trans
    ((commonFrequency_coprimeHarmonic_le_unrestricted N R).trans (commonFrequency_coprimeHarmonic_le RPos))
  have betaNonneg : 0 ≤ beta := commonFrequency_short_beta_nonneg freezeLower shortMassPos
  have logWidthNonneg := commonFrequency_conductorLogWidth_nonneg lengthLower
  have minimumPos : 0 < commonFrequencyMinimumConductor length :=
    (by norm_num : (0 : ℝ) < 9000).trans (commonFrequency_minimumConductor_gt lengthLower)
  have longMassNonneg : 0 ≤ longMass := (Finset.sum_nonneg (fun _ _ => by positivity)).trans longDiagonal
  have coefficientPos : 0 ≤ commonFrequencyHighK length := by unfold commonFrequencyHighK; positivity
  have headMassNonneg : 0 ≤ headMass := Finset.sum_nonneg (fun selected _ => commonFrequency_head_weight_nonneg N selected)
  obtain ⟨headMassBound, headProductBound⟩ := commonFrequency_head_weight_moments N
  have weightNonneg (group : CommonFrequencyHighGroup) (_ : group ∈ groups) : 0 ≤ commonFrequencyHighGroupWeight N group :=
    mul_nonneg (mul_nonneg (commonFrequency_head_weight_nonneg N group.1) (upperSwitchSelbergWeight_nonneg group.2.1))
      (commonFrequency_selbergC_nonneg group.2.2.2)
  have shortNonneg (group : CommonFrequencyHighGroup) (_ : group ∈ groups) :
      0 ≤ commonFrequencyHighGroupShort N length beta group := by
    unfold commonFrequencyHighGroupShort
    exact Finset.sum_nonneg (fun u _ => mul_nonneg (commonFrequency_selbergC_nonneg u) (by unfold commonFrequencyHighShortTop; positivity))
  have longNonneg (group : CommonFrequencyHighGroup) (_ : group ∈ groups) : 0 ≤ commonFrequencyHighGroupLong length group := by
    unfold commonFrequencyHighGroupLong commonFrequencyGroupWidth
    exact mul_nonneg (mul_nonneg (by norm_num) coefficientPos) (div_nonneg RPos.le (by positivity))
  let value (group : CommonFrequencyHighGroup) := commonFrequencyActualHighGroupValue lengthLower
    (commonFrequencyHeadModulus group.1) group.2.1 group.2.2.1 group.2.2.2 frequency
  have groupBound (group : CommonFrequencyHighGroup) (member : group ∈ groups) :
      value group ≤ lastCap * sqrt (shortMass * commonFrequencyHighGroupShort N length beta group) *
        sqrt (longMass * commonFrequencyHighGroupLong length group) := by
    obtain ⟨selected, row, column, last⟩ := commonFrequency_highGroup_mem.mp member
    exact centralSwitched_high_group_le lengthLower freezeLower anchor (commonFrequency_head_modulus_dvd selected)
      row column last shortMassPos lastCapNonneg frequency (shortDiagonal _ row) longDiagonal lastColumn
  have totals := commonFrequency_actual_high_head_totals_full lengthLower betaNonneg
  exact commonFrequency_high_normalized_outer_bound groups (commonFrequencyHighGroupWeight N)
    (commonFrequencyHighGroupShort N length beta) (commonFrequencyHighGroupLong length) value
    (R := R) (harmonic := harmonic) (shortTop := commonFrequencyHighShortTop length) (beta := beta)
    (logWidth := commonFrequencyConductorLogWidth length) (minimum := commonFrequencyMinimumConductor length)
    (K := commonFrequencyHighK length) (conductorProduct := upperSwitchSelbergLargeCorrection N 7) (length := length)
    (headMass := headMass) (headReciprocal := headReciprocal)
    RPos harmonicNonneg (exp_pos _).le betaNonneg logWidthNonneg minimumPos coefficientPos
    (upperSwitchSelbergLargeCorrection_pos N 7) shortMassPos.le longMassNonneg lastCapNonneg
    headMassNonneg headMassBound headProductBound weightNonneg shortNonneg longNonneg groupBound totals.1 totals.2

private theorem centralSwitched_high_pointwise_le [GeneralizedRiemannHypothesis] {N : ℕ}
    {anchor shortMass longMass longCharge upperCharge longSlope upperSlope offset slope : ℝ}
    (anchorLower : 90 ≤ anchor) (ordered : anchor ≤ log (N : ℝ))
    (shortMassPos : 0 < shortMass)
    (shortCap : ∀ r, (∑ p ∈ commonFrequencyShortEnergyPrimes N r,
      ((commonFrequencyShortWindow (anchorLower.trans ordered)).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ shortMass)
    (longCap : (∑ p ∈ commonFrequencyLongDifferencePrimes N,
      ((commonFrequencyLongWindow (anchorLower.trans ordered)).ramp (log (p : ℝ)) -
        (commonFrequencyUpperWindow (anchorLower.trans ordered)).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ longMass)
    (longChargeNonneg : 0 ≤ longCharge) (upperChargeNonneg : 0 ≤ upperCharge)
    (longChargeBound : commonFrequencyFrozenLongCharge anchor anchorLower ≤ longCharge)
    (upperChargeBound : commonFrequencyFrozenUpperCharge anchor anchorLower ≤ upperCharge)
    (longSlopeBound : commonFrequencyFrozenLongSlope anchor ≤ longSlope)
    (upperSlopeBound : commonFrequencyFrozenUpperSlope anchor ≤ upperSlope)
    (offsetNonneg : 0 ≤ offset) (slopeNonneg : 0 ≤ slope)
    (offsetCap : longCharge + 7.322 * longSlope + upperCharge + 1.326 * upperSlope ≤ offset)
    (slopeCap : longSlope + upperSlope ≤ slope) (height : ℝ) :
    let lengthLower := anchorLower.trans ordered
    let length := log (N : ℝ)
    let ell := log (105 * upperSwitchSelbergLevel length ^ 2)
    upperSwitchSelbergLargeCorrection N 7 * commonFrequencyHighBlockNormSum lengthLower height ≤
      (8 * upperSwitchSelbergHeadDensity N) * commonFrequencyHighConductorFactor length anchor shortMass *
        sqrt (shortMass * longMass) * (offset + slope * (ell + log (4 + |height|))) := by
  intro lengthLower length ell
  let lastCap := offset + slope * (ell + log (4 + |height|))
  have NPos : 0 < N := by
    by_contra! nonpositive
    have zero : N = 0 := by omega
    have lower := anchorLower.trans ordered
    norm_num [zero] at lower
  have logHeight : 0 ≤ log (4 + |height|) := log_nonneg (by linarith only [abs_nonneg height])
  have ellNonneg : 0 ≤ ell := commonFrequency_high_conductor_log_nonneg lengthLower
  have lastNonneg : 0 ≤ lastCap :=
    add_nonneg offsetNonneg (mul_nonneg slopeNonneg (add_nonneg ellNonneg logHeight))
  have onlyLast : ∀ {q : ℕ}, 0 < q → (q : ℝ) ≤ 105 * upperSwitchSelbergLevel length ^ 2 →
      ∀ χ : DirichletCharacter ℂ q, 1 < χ.conductor →
        ‖Section4Windows.primeColumn ((range N).filter Nat.Prime)
          (fun x => (commonFrequencyLongWindow lengthLower).ramp x + (commonFrequencyUpperWindow lengthLower).ramp x)
          height χ‖ ≤ lastCap := by
    intro q qPos modulus χ conductor
    let : NeZero q := ⟨qPos.ne'⟩
    have bound := commonFrequency_high_lastColumn_le χ conductor NPos anchorLower ordered modulus
      longChargeNonneg upperChargeNonneg longChargeBound upperChargeBound longSlopeBound upperSlopeBound height
    exact bound.trans (add_le_add offsetCap (mul_le_mul_of_nonneg_right slopeCap (add_nonneg ellNonneg logHeight)))
  have grouped := centralSwitched_high_group_total_le lengthLower anchorLower ordered
    shortMassPos lastNonneg height
    (fun r _ => shortCap r) longCap onlyLast
  have physical := commonFrequency_physical_high_blocks_le lengthLower height
  have productPos := (upperSwitchSelbergLargeCorrection_pos N 7).le
  calc
    _ ≤ upperSwitchSelbergLargeCorrection N 7 * ((8 * upperSwitchSelbergHeadDensity N) *
        (∑ group ∈ commonFrequencyHighGroups N length, commonFrequencyHighGroupWeight N group *
          commonFrequencyActualHighGroupValue lengthLower (commonFrequencyHeadModulus group.1)
            group.2.1 group.2.2.1 group.2.2.2 height)) := mul_le_mul_of_nonneg_left physical productPos
    _ ≤ (8 * upperSwitchSelbergHeadDensity N) * (commonFrequencyHighConductorFactor length anchor shortMass *
        (lastCap * sqrt (shortMass * longMass))) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left grouped (mul_nonneg (by norm_num) (upperSwitchSelbergHeadDensity_pos N).le)
    _ = _ := by unfold lastCap; ring

/-- The true high-band numerator at the common freeze 90, after enlarging positive blocks. -/
theorem centralSwitched_legacyHighEnvelope_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (positive : 0 < N) (lower : 90 ≤ log (N : ℝ))
    (shortMass : ∀ r, (∑ p ∈ commonFrequencyShortEnergyPrimes N r,
      ((commonFrequencyShortWindow lower).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ 1.33471)
    (longMass : (∑ p ∈ commonFrequencyLongDifferencePrimes N,
      ((commonFrequencyLongWindow lower).ramp (log (p : ℝ)) -
        (commonFrequencyUpperWindow lower).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ 0.31306) :
    let length := log (N : ℝ)
    let factor := commonFrequencyHighConductorFactor length 90 1.33471
    let mellin := commonFrequencyHighMellinPrice 1.33471 0.31306 2.173 0.3502 length
    upperSwitchSelbergLargeCorrection N 7 * sprintTailSwitchedLegacyHighEnvelope lower ≤
      (8 * upperSwitchSelbergHeadDensity N) * sqrt (N : ℝ) * (factor * mellin) := by
  intro length factor mellin
  have factorNonnegative : 0 ≤ factor := by unfold factor commonFrequencyHighConductorFactor; positivity
  have densityNonnegative : 0 ≤ 8 * upperSwitchSelbergHeadDensity N :=
    mul_nonneg (by norm_num) (upperSwitchSelbergHeadDensity_pos N).le
  have integral := commonFrequency_physical_high_integral_le lower
    (mul_nonneg (mul_nonneg densityNonnegative factorNonnegative) (sqrt_nonneg (1.33471 * 0.31306)))
    (by norm_num : (0 : ℝ) ≤ 2.173) (by norm_num : (0 : ℝ) ≤ 0.3502)
    (centralSwitched_high_pointwise_le (anchor := 90) le_rfl lower (by norm_num) shortMass longMass
      (by norm_num) (by norm_num) commonFrequency_frozenLongNumbers_ninety.1 commonFrequency_frozenUpperNumbers_ninety.1
      commonFrequency_frozenLongNumbers_ninety.2 commonFrequency_frozenUpperNumbers_ninety.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  refine (sprintTailSwitched_legacyHighEnvelope_le_integral lower positive).trans ?_
  refine (mul_le_mul_of_nonneg_left integral.2 (sqrt_nonneg _)).trans_eq ?_
  unfold mellin commonFrequencyHighMellinPrice
  ring

#print axioms centralSwitched_legacyHighEnvelope_le

end

end ChenSections.MiddleRevised
