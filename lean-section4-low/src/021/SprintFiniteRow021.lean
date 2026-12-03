import SprintFinitePaidScoreGap
import SprintFiniteRow021OrdinaryRoot
import SprintFiniteHigh021SplitPayment
import SprintLowOrdinary021Actual
import SprintLowOrdinary021TerminalActual
import SprintRow021PrincipalPhysical
import SprintRow021Spectrum
import SprintBatchRows022To029

namespace UnifiedSievePilot

open Real ChenSections

/-- The actual sieve gap through the transition at prime 71. -/
theorem sprintFiniteRow021 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4535 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4547 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [left]
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthPositive)
  have leftDecimal : (45.35 : ℝ) ≤ log (N : ℝ) := by convert left using 1 <;> norm_num
  have rightDecimal : log (N : ℝ) ≤ 45.47 := by convert right using 1 <;> norm_num
  have ordinary : (0.24253 : ℝ) * sieveScale N + sampleOmittedRefund N ≤ actualOrdinaryScore N :=
    actualOrdinaryScore_ge_of_payment_prices lengthPositive ordinaryPilotPruningBases ordinaryPilotPruningBases_prime
      (sprintFinite021_root_pruned_lower_GRH even left right) (ordinaryLow021_lowMarkRefund_GRH even left right)
      (sprintFiniteHigh021_actualHighPayment_split left right) (ordinaryLow021_terminalPilot_le_GRH left right)
      (by norm_num)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right]) ordinary
    (sprintRow021_diagonal_GRH left right) (sprintRow021Spectrum_row positive leftDecimal rightDecimal)
    (by norm_num) (by norm_num) (by norm_num)

theorem sprintBatchRows021To029 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4535 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4691 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  by_cases first : log (N : ℝ) ≤ (4547 / 100 : ℝ)
  · exact sprintFiniteRow021 even left first
  · exact sprintBatchRows022To029 even (le_of_not_ge first) right

#print axioms sprintFiniteRow021
#print axioms sprintBatchRows021To029

end UnifiedSievePilot
