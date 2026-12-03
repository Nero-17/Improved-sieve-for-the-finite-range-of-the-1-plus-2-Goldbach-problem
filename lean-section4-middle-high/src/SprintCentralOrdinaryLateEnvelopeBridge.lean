import SprintCentralOrdinaryLateGroupSum
import SprintCentralOrdinaryLateEnvelopeFinal
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Real
open scoped Classical

open private CentralLateAPExpression.a CentralLateAPExpression.c CentralLateAPExpression.t
  CentralLateAPExpression.primeCount CentralLateAPExpression.inverseLevel CentralLateAPExpression.endpointMean
  CentralLateAPExpression.markedWidth CentralLateAPExpression.remainingLevel CentralLateAPExpression.reciprocalWindow
  CentralLateAPExpression.groupRejections CentralLateAPExpression.groupTriples CentralLateAPExpression.groupElementary
  from SprintCentralOrdinaryLateEnvelope
open private centralLast_group_endpoints_strict from SprintCentralOrdinaryGroupProducts
open private centralOrdinary_lateGroup_charge_upper from SprintCentralOrdinaryLateGroup

noncomputable section

private theorem centralLate_eval_add (length : ℝ) (x y : CentralLateAPExpression) :
    (x + y).evaluate length = x.evaluate length + y.evaluate length := rfl

private theorem centralLate_eval_neg (length : ℝ) (x : CentralLateAPExpression) :
    (-x).evaluate length = -x.evaluate length := rfl

private theorem centralLate_eval_sub (length : ℝ) (x y : CentralLateAPExpression) :
    (x - y).evaluate length = x.evaluate length - y.evaluate length := by
  change x.evaluate length + -y.evaluate length = _
  rw [sub_eq_add_neg]

private theorem centralLate_eval_mul (length : ℝ) (x y : CentralLateAPExpression) :
    (x * y).evaluate length = x.evaluate length * y.evaluate length := rfl

private theorem centralLate_eval_div (length : ℝ) (x y : CentralLateAPExpression) :
    (x / y).evaluate length = x.evaluate length / y.evaluate length := rfl

private theorem centralLate_eval_pow (length : ℝ) (x : CentralLateAPExpression) (n : ℕ) :
    (x^n).evaluate length = x.evaluate length^n := rfl

private theorem centralLate_eval_ite (length : ℝ) (condition : Prop) [Decidable condition]
    (first second : CentralLateAPExpression) :
    (if condition then first else second).evaluate length =
      if condition then first.evaluate length else second.evaluate length := by
  split <;> rfl

theorem centralOrdinary_late_chargePrice_eval {length charge : ℝ}
    (ready : 4 < ((19 / 40) / 0.998529) * length - charge) :
    centralOrdinaryLateChargePrice length charge =
      1.02 / (((19 / 40) / 0.998529) * length - charge) *
        (1 + 1 / (((19 / 40) / 0.998529) * length - charge - 4)) +
          1 / (2 * ((3 / 32) * length)) := by
  unfold centralOrdinaryLateChargePrice
  rw [centralOrdinary_logCountPrice_eq ready]
  ring

private theorem centralOrdinary_lateGroup_endpoints_ready {length : ℝ}
    (lower : 108 ≤ length) (group : Fin 3) (right : Bool) :
    4 < ((19 / 40) / 0.998529) * length -
      (centralLastPrimeMaxCharge (CentralLateAPExpression.endpoint group right) : ℝ) := by
  have maximum := centralOrdinary_lateGroup_charge_upper group
  have firstLe : (centralLastPrimeMaxCharge (centralLastPrimeGroupLeft group) : ℝ) ≤
      (centralLastPrimeMaxCharge (centralLastPrimeGroupRight group) : ℝ) :=
    (Rat.cast_lt.mpr (centralLast_group_endpoints_strict group).1).le
  cases right <;> simp only [CentralLateAPExpression.endpoint, Bool.false_eq_true, if_false, if_true]
  all_goals linarith only [lower, maximum, firstLe]

theorem centralOrdinary_late_groupPrice_eval {length : ℝ} (lower : 108 ≤ length) (group : Fin 3) :
    centralOrdinaryLateGroupRealPrice length group =
      (CentralLateAPExpression.groupCost (decide (134 ≤ length)) group).evaluate length := by
  have left := centralOrdinary_late_chargePrice_eval (centralOrdinary_lateGroup_endpoints_ready lower group false)
  have right := centralOrdinary_late_chargePrice_eval (centralOrdinary_lateGroup_endpoints_ready lower group true)
  simp only [CentralLateAPExpression.endpoint, Bool.false_eq_true, if_false, if_true] at left right
  have expose : centralOrdinaryLateActivePair length group ↔
      group = 0 ∨ (group = 1 ∧ decide (134 ≤ length) = true) := by
    simp [centralOrdinaryLateActivePair]
  unfold centralOrdinaryLateGroupRealPrice CentralLateAPExpression.groupCost
  rw [propext expose]
  simp only [CentralLateAPExpression.groupRejections, CentralLateAPExpression.groupTriples,
    CentralLateAPExpression.groupElementary, CentralLateAPExpression.endpointMean,
    CentralLateAPExpression.inverseLevel, CentralLateAPExpression.primeCount, CentralLateAPExpression.markedWidth,
    CentralLateAPExpression.remainingLevel, CentralLateAPExpression.reciprocalWindow,
    CentralLateAPExpression.a, CentralLateAPExpression.c, CentralLateAPExpression.t,
    centralLate_eval_add, centralLate_eval_neg, centralLate_eval_sub, centralLate_eval_mul,
    centralLate_eval_div, centralLate_eval_pow, centralLate_eval_ite,
    CentralLateAPExpression.evaluate, CentralLateAPExpression.endpoint, Bool.false_eq_true,
    if_false, if_true, centralOrdinaryLateElementaryPrice, centralOrdinaryLateTripleLevel,
    centralOrdinaryPrimeEnvelope, left, right]
  split_ifs <;> push_cast <;> ring

theorem centralOrdinary_late_tailPrice_eval {length : ℝ} (lower : 108 ≤ length) :
    0.0001455 * centralOrdinaryLateTailShape length =
      CentralLateAPExpression.tailCost.evaluate length := by
  have fee := centralOrdinary_logCountPrice_eq
    (show (4 : ℝ) < (0.475 - 3 * (3 / 32)) * length by linarith only [lower])
  unfold centralOrdinaryLateTailShape CentralLateAPExpression.tailCost
  dsimp only
  rw [fee]
  simp only [CentralLateAPExpression.inverseLevel, CentralLateAPExpression.a, centralLate_eval_add,
    centralLate_eval_neg, centralLate_eval_sub, centralLate_eval_mul, centralLate_eval_div, centralLate_eval_pow,
    CentralLateAPExpression.evaluate]
  push_cast
  ring

#print axioms centralOrdinary_late_groupPrice_eval
#print axioms centralOrdinary_late_tailPrice_eval

end
end UnifiedSievePilot
