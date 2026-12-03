import SprintCentralOrdinaryLateRankFive
import SprintCentralOrdinaryLateRankSplit
import SprintCentralOrdinaryMarkedHigh
import SprintCentralOrdinaryMarkedCoarse

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

def centralOrdinaryLateActivePair (length : ℝ) (group : Fin 3) : Prop :=
  group = 0 ∨ (group = 1 ∧ 134 ≤ length)

noncomputable def centralOrdinaryLateLargeMarkPrice (length : ℝ) (group : Fin 3) (last : ℕ) : ℝ :=
  let charge := (centralLastPrimeMaxCharge last : ℝ)
  let level := centralOrdinaryLateTripleLevel length charge
  let width := (((19 / 40) / 0.998529 - 21 / 80) / 3) * length
  if centralOrdinaryLateActivePair length group then
    (1.1 * 3 / 4) * exp (charge - width) * centralOrdinaryPrimeEnvelope width^2 / level
  else
    (log ((3 / 32) * length) + 0.26282 - (tailLastPrimeReciprocalPrefix last : ℝ))^2 / (4 * level)

def centralOrdinaryLateElementaryPrice (length charge : ℝ) : ℝ :=
  let level := centralOrdinaryLateTripleLevel length charge
  let short := centralOrdinaryPrimeEnvelope ((3 / 32) * length)
  exp ((3 * (3 / 32) - (19 / 40) / 0.998529) * length + charge) * short^3 / 6 +
    exp (-4) * centralOrdinaryPrimeEnvelope level * short^2 / 4

def centralOrdinaryLateFinitePrice (length : ℝ) (group : Fin 3) (last : ℕ) : ℝ :=
  centralOrdinaryLateRankFivePrice length last +
    centralOrdinaryLateLargeMarkPrice length group last +
    centralOrdinaryLateElementaryPrice length (centralLastPrimeMaxCharge last : ℝ)

theorem centralOrdinary_late_finite_level_bounds {length : ℝ} {group : Fin 3} {last : ℕ}
    (lower : 108 ≤ length) (member : last ∈ centralLastPrimeGroup group) :
    (3 / 32) * length ≤ centralOrdinaryLateTripleLevel length (centralLastPrimeMaxCharge last : ℝ) := by
  have applied := centralOrdinary_lateTriple_positive lower group
  have maxPrice := (centralLast_group_charge_coordinates member).2
  unfold centralOrdinaryLateTripleLevel at *
  linarith only [applied, maxPrice]

theorem centralOrdinary_late_largerMark_fiber [GeneralizedRiemannHypothesis]
    {N last : ℕ} {group : Fin 3} (lower : 108 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285)
    (member : last ∈ centralLastPrimeGroup group)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    let length := log (N : ℝ)
    let tested := centralOrdinaryLastDrawCutoff length last (sample last)
    let level := centralOrdinaryLateTripleLevel length (centralLastPrimeMaxCharge last : ℝ)
    (((tailDistributionMarkedTriples N last sample).filter (fun entry => exp level < (entry.1 : ℝ))).card : ℝ) / 2 ≤
      tested * centralOrdinaryLateLargeMarkPrice length group last := by
  intro length tested level
  have testedPositive : 0 < tested := exp_pos _
  have levelLarge := centralOrdinary_late_finite_level_bounds lower member
  have lowerMark : 4500 ≤ exp level :=
    (centralOrdinary_late_cutoff_large lower).trans (exp_le_exp.mpr levelLarge)
  have largeLast := (centralLast_group_physical member).2.1
  have cutoffLog := centralOrdinary_late_drawCutoff_log (length := length) member (unit last)
  have cutoffLower : exp (((19 / 40) / 0.998529) * length - (centralLastPrimeMaxCharge last : ℝ)) ≤ tested := by
    exact (exp_le_exp.mpr cutoffLog).trans_eq (exp_log testedPositive)
  unfold centralOrdinaryLateLargeMarkPrice
  split
  · have estimate := centralOrdinary_markedTriple_largeMarks_le lower upper largeLast sample unit
      lowerMark testedPositive cutoffLower
    dsimp only at estimate
    rw [log_exp] at estimate
    rw [mul_comm tested]
    exact (div_le_iff₀ testedPositive).mp estimate
  · have gate := centralOrdinary_late_drawCutoff_gates lower largeLast sample unit
    have estimated := centralOrdinary_markedTriple_harmonic_le lower largeLast sample unit
      lowerMark testedPositive gate
    dsimp only at estimated
    rw [log_exp] at estimated
    have lastInside : (last : ℝ) ≤ exp ((3 / 32) * length) := by
      have bounded := (centralLast_group_physical member).2.2.1
      have lastBound : (last : ℝ) ≤ 251 := by exact_mod_cast (show last ≤ 251 by omega)
      exact lastBound.trans ((by norm_num : (251 : ℝ) ≤ 4500).trans (centralOrdinary_late_cutoff_large lower))
    have harmonic := centralOrdinary_latePredecessorMass lower last lastInside
    rw [← centralOrdinary_predecessor_harmonic_eq length last (by omega)] at harmonic
    have estimate := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg (fun p hp => by positivity)) harmonic 2)
      (show 0 ≤ 4 * level by dsimp only [level] at levelLarge ⊢; linarith only [lower, levelLarge])
    rw [mul_comm tested]
    exact (div_le_iff₀ testedPositive).mp (estimated.trans estimate)

/-- Sum the three physically distinct rank portions at a finite last
prime. The elementary input concerns only root triples and small marks. -/
theorem centralOrdinary_late_finite_of_elementary [GeneralizedRiemannHypothesis]
    {N last : ℕ} {group : Fin 3} (lower : 108 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285)
    (member : last ∈ centralLastPrimeGroup group)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    let length := log (N : ℝ)
    let tested := centralOrdinaryLastDrawCutoff length last (sample last)
    let charge := (centralLastPrimeMaxCharge last : ℝ)
    let level := centralOrdinaryLateTripleLevel length charge
    (((tailDistributionRootTriples N last sample).card : ℝ) +
        (((tailDistributionMarkedTriples N last sample).filter (fun entry => (entry.1 : ℝ) ≤ exp level)).card : ℝ) / 2 ≤
      tested * centralOrdinaryLateElementaryPrice length charge) →
    tailDistributionNonSingletonCount N last sample ≤ tested * centralOrdinaryLateFinitePrice length group last := by
  intro length tested charge level elementary
  have high := centralOrdinary_late_rankFive_fiber lower member sample unit
  have marked := centralOrdinary_late_largerMark_fiber lower upper member sample unit
  rw [centralOrdinary_nonSingleton_split sample, centralOrdinary_markedTriple_split sample (exp level)]
  unfold centralOrdinaryLateFinitePrice
  dsimp only at high marked
  dsimp only [tested, charge, level, length] at elementary ⊢
  nlinarith only [high, marked, elementary]

#print axioms centralOrdinary_late_finite_of_elementary

end
end UnifiedSievePilot
