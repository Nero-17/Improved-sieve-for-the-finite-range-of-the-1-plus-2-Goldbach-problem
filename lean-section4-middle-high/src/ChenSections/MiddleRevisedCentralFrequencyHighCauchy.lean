import ChenSections.MiddleRevisedCentralFrequencyActualGroup
import ChenSections.MiddleRevisedCentralFrequencyHighTotals
import ChenSections.MiddleRevisedCentralFrequencyAggregate
import ChenSections.MiddleRevisedCentralFrequencyHead

namespace ChenSections.MiddleRevised

open Finset Real Section4Windows
open scoped Classical

noncomputable section

abbrev CommonFrequencyHighGroup := Σ _ : Finset ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ

def commonFrequencyHighGroups (N : ℕ) (length : ℝ) : Finset CommonFrequencyHighGroup :=
  upperSwitchSelbergHeadPrimes.powerset.sigma (fun selected =>
    (upperSwitchSelbergIndices N (upperSwitchSelbergLevel length)).sigma (fun r =>
      (commonFrequencyHighColumns N length).sigma (fun j =>
        commonFrequencyHighVSet N length (commonFrequencyHeadModulus selected) r j)))

def commonFrequencyHighGroupWeight (N : ℕ) (group : CommonFrequencyHighGroup) : ℝ :=
  commonFrequencyHeadWeight N group.1 * upperSwitchSelbergWeight group.2.1 * commonFrequencySelbergC group.2.2.2

def commonFrequencyHighGroupShort (N : ℕ) (length beta : ℝ) (group : CommonFrequencyHighGroup) : ℝ :=
  let head := commonFrequencyHeadModulus group.1
  let r := group.2.1
  let j := group.2.2.1
  let v := group.2.2.2
  ∑ u ∈ commonFrequencyHighUSet N length head r j v,
    commonFrequencySelbergC u * (1 + commonFrequencyHighShortTop length * beta / (2 * ((head : ℝ) * j * v * u)))

def commonFrequencyHighGroupLong (length : ℝ) (group : CommonFrequencyHighGroup) : ℝ :=
  2 * commonFrequencyHighK length * commonFrequencyGroupWidth (upperSwitchSelbergLevel length) group.2.1 group.2.2.1

theorem commonFrequency_highGroup_mem {N : ℕ} {length : ℝ} {group : CommonFrequencyHighGroup} :
    group ∈ commonFrequencyHighGroups N length ↔
      group.1 ∈ upperSwitchSelbergHeadPrimes.powerset ∧
        group.2.1 ∈ upperSwitchSelbergIndices N (upperSwitchSelbergLevel length) ∧
        group.2.2.1 ∈ commonFrequencyHighColumns N length ∧
        group.2.2.2 ∈ commonFrequencyHighVSet N length (commonFrequencyHeadModulus group.1) group.2.1 group.2.2.1 := by
  simp only [commonFrequencyHighGroups, Finset.mem_sigma]

theorem commonFrequency_actual_high_head_totals_full {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ))
    {beta : ℝ} (betaNonneg : 0 ≤ beta) :
    let length := log (N : ℝ)
    let R := upperSwitchSelbergLevel length
    let W := commonFrequencyTailWeight (upperSwitchSelbergLargeCorrection N 7) length
    let harmonic := commonFrequencyHarmonicUpper R
    let headMass := ∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset, commonFrequencyHeadWeight N selected
    let headReciprocal := ∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
      commonFrequencyHeadWeight N selected / (commonFrequencyHeadModulus selected : ℝ)
    let lengthTerm := commonFrequencyConductorLength R harmonic (commonFrequencyHighShortTop length) beta
      (commonFrequencyConductorLogWidth length) (commonFrequencyMinimumConductor length)
    let groups := commonFrequencyHighGroups N length
    (∑ group ∈ groups, commonFrequencyHighGroupWeight N group * commonFrequencyHighGroupLong length group) ≤
      (2 * commonFrequencyHighK length * R ^ 2 * commonFrequencyConductorA R harmonic / W) * headMass ∧
    (∑ group ∈ groups, commonFrequencyHighGroupWeight N group * commonFrequencyHighGroupShort N length beta group) ≤
      (R ^ 2 / W ^ 2) * (commonFrequencyConductorB R harmonic * headMass + lengthTerm * headReciprocal) := by
  intro length R W harmonic headMass headReciprocal lengthTerm groups
  let heads := upperSwitchSelbergHeadPrimes.powerset
  let rows := upperSwitchSelbergIndices N R
  let columns := commonFrequencyHighColumns N length
  let shortTop := commonFrequencyHighShortTop length
  let longScale := 2 * commonFrequencyHighK length
  have shortTopNonneg : 0 ≤ shortTop := (exp_pos _).le
  have longScaleNonneg : 0 ≤ longScale := by unfold longScale commonFrequencyHighK upperSwitchSelbergLevel; positivity
  let fixedLong (selected : Finset ℕ) := ∑ r ∈ rows, upperSwitchSelbergWeight r *
    ∑ j ∈ columns, ∑ v ∈ commonFrequencyHighVSet N length (commonFrequencyHeadModulus selected) r j,
      commonFrequencySelbergC v * commonFrequencyHighGroupLong length ⟨selected, r, j, v⟩
  let fixedShort (selected : Finset ℕ) := ∑ r ∈ rows, upperSwitchSelbergWeight r *
    ∑ j ∈ columns, ∑ v ∈ commonFrequencyHighVSet N length (commonFrequencyHeadModulus selected) r j,
      commonFrequencySelbergC v * commonFrequencyHighGroupShort N length beta ⟨selected, r, j, v⟩
  have fixed (selected : Finset ℕ) (member : selected ∈ heads) :
      fixedLong selected ≤ longScale * R ^ 2 * commonFrequencyConductorA R harmonic / W ∧
      fixedShort selected ≤ (R ^ 2 / W ^ 2) *
        (commonFrequencyConductorB R harmonic + lengthTerm / (commonFrequencyHeadModulus selected : ℝ)) := by
    have totals := commonFrequency_actual_high_conductor_totals_full lengthLower (commonFrequency_head_modulus_dvd member)
      shortTopNonneg betaNonneg
    constructor
    · calc
        fixedLong selected = longScale * (∑ r ∈ rows, upperSwitchSelbergWeight r *
            ∑ j ∈ columns, ∑ v ∈ commonFrequencyHighVSet N length (commonFrequencyHeadModulus selected) r j,
              commonFrequencySelbergC v * commonFrequencyGroupWidth R r j) := by
          unfold fixedLong
          simp only [commonFrequencyHighGroupLong, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro v _
          unfold longScale
          ring
        _ ≤ longScale * ((R ^ 2 / W) * commonFrequencyConductorA R harmonic) :=
          mul_le_mul_of_nonneg_left totals.1 longScaleNonneg
        _ = _ := by ring
    · have combined := add_le_add totals.2.1 totals.2.2
      unfold fixedShort commonFrequencyHighGroupShort
      simp only [mul_add, mul_one, Finset.sum_add_distrib]
      exact combined.trans_eq (by ring)
  have longEq : (∑ group ∈ groups, commonFrequencyHighGroupWeight N group * commonFrequencyHighGroupLong length group) =
      ∑ selected ∈ heads, commonFrequencyHeadWeight N selected * fixedLong selected := by
    unfold groups commonFrequencyHighGroups fixedLong
    simp only [Finset.sum_sigma, commonFrequencyHighGroupWeight, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro selected _
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro v _
    ring
  have shortEq : (∑ group ∈ groups, commonFrequencyHighGroupWeight N group * commonFrequencyHighGroupShort N length beta group) =
      ∑ selected ∈ heads, commonFrequencyHeadWeight N selected * fixedShort selected := by
    unfold groups commonFrequencyHighGroups fixedShort
    simp only [Finset.sum_sigma, commonFrequencyHighGroupWeight, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
      Finset.sum_congr rfl (fun _ _ => by ring))))
  constructor
  · rw [longEq]
    calc
      _ ≤ ∑ selected ∈ heads, commonFrequencyHeadWeight N selected *
          (longScale * R ^ 2 * commonFrequencyConductorA R harmonic / W) :=
        Finset.sum_le_sum fun selected member => mul_le_mul_of_nonneg_left (fixed selected member).1
          (commonFrequency_head_weight_nonneg N selected)
      _ = _ := by rw [← Finset.sum_mul]; unfold headMass longScale; ring
  · rw [shortEq]
    calc
      _ ≤ ∑ selected ∈ heads, commonFrequencyHeadWeight N selected * (R ^ 2 / W ^ 2) *
          (commonFrequencyConductorB R harmonic + lengthTerm / (commonFrequencyHeadModulus selected : ℝ)) := by
        apply Finset.sum_le_sum
        intro selected member
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (fixed selected member).2 (commonFrequency_head_weight_nonneg N selected)
      _ = _ := by
        unfold headMass headReciprocal
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro selected _
        ring

/-- The actual grouped high-conductor expression has the normalized R009 scalar bound. -/
theorem commonFrequency_actual_high_group_total_full_le [GeneralizedRiemannHypothesis]
    {N : ℕ} {freeze shortMass longMass lastCap : ℝ}
    (tail : 280 ≤ log (N : ℝ))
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
    exact commonFrequency_actual_high_group_full_le tail lengthLower freezeLower anchor (commonFrequency_head_modulus_dvd selected)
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

#print axioms commonFrequency_actual_high_group_total_full_le

end

end ChenSections.MiddleRevised
