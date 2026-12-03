import SprintCentralOrdinaryLateElementary
import SprintCentralOrdinaryLateFiniteActual

namespace UnifiedSievePilot

open Real ChenSections
open scoped Classical

noncomputable section

/-- The exact root-triple and small-mark populations satisfy the elementary
input at the actual sampled last-prime cutoff. -/
theorem centralOrdinary_late_finite_elementary_actual [GeneralizedRiemannHypothesis]
    {N last : ℕ} {group : Fin 3} (lower : 108 ≤ log (N : ℝ))
    (member : last ∈ centralLastPrimeGroup group) (sample : ℕ → ℝ)
    (unit : 0 ≤ sample last ∧ sample last ≤ 1) :
    let length := log (N : ℝ)
    let tested := centralOrdinaryLastDrawCutoff length last (sample last)
    let charge := (centralLastPrimeMaxCharge last : ℝ)
    let level := centralOrdinaryLateTripleLevel length charge
    ((tailDistributionRootTriples N last sample).card : ℝ) +
      (((tailDistributionMarkedTriples N last sample).filter
        (fun entry => (entry.1 : ℝ) ≤ exp level)).card : ℝ) / 2 ≤
      tested * centralOrdinaryLateElementaryPrice length charge := by
  intro length tested charge level
  have lowerCutoff := centralOrdinary_late_drawCutoff_log (length := length) member unit
  have testedPositive : 0 < tested := exp_pos _
  have cutoffBound : exp (((19 / 40) / 0.998529) * length - charge) ≤ tested :=
    (exp_le_exp.mpr lowerCutoff).trans_eq (exp_log testedPositive)
  exact centralOrdinary_late_elementary_at_cutoff lower sample charge tested cutoffBound
    (centralOrdinary_late_finite_level_bounds lower member)

/-- The elementary part, the sharp large-mark part and the higher ranks
now give the full finite tested-last-prime bound. -/
theorem centralOrdinary_late_finite_actual [GeneralizedRiemannHypothesis]
    {N last : ℕ} {group : Fin 3} (lower : 108 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285)
    (member : last ∈ centralLastPrimeGroup group)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    tailDistributionNonSingletonCount N last sample ≤
      centralOrdinaryLastDrawCutoff (log (N : ℝ)) last (sample last) *
        centralOrdinaryLateFinitePrice (log (N : ℝ)) group last :=
  centralOrdinary_late_finite_of_elementary lower upper member sample unit
    (centralOrdinary_late_finite_elementary_actual lower member sample (unit last))

#print axioms centralOrdinary_late_finite_elementary_actual
#print axioms centralOrdinary_late_finite_actual

end
end UnifiedSievePilot
