import PilotMarkedMassScan
import OrdinaryDirectedLog

namespace UnifiedSievePilot

def pilotMarkedLogTick : ℕ → ℕ
  | 11 => 269763219
  | 13 => 282144430
  | 17 => 303558573
  | 19 => 312846642
  | 23 => 329226893
  | 29 => 349680721
  | 31 => 355662961
  | 37 => 371712139
  | 41 => 381129765
  | 43 => 385523012
  | 47 => 393765096
  | 53 => 404969776
  | 59 => 415035062
  | 61 => 418175100
  | 67 => 427039095
  | 71 => 432536635
  | 73 => 435175172
  | 79 => 442694059
  | _ => 0

private def pilotMarkedLogTickCheck (prime : ℕ) : Bool :=
  decide (3 < prime ∧ 2 ^ prime.log2 ≤ prime ∧
    (ordinaryRationalLog prime prime.log2 20).2 * ((prime : ℚ) - 2) / ((prime : ℚ) - 3) ≤
      (pilotMarkedLogTick prime : ℚ) / 100000000)

private theorem pilotMarkedLogTicks_checked :
    (rootPrimes 79).all pilotMarkedLogTickCheck = true := by
  rw [pilotRootPrimes79]
  decide +kernel

/-- The manuscript's integer moment tick is an upward enclosure of the
weighted logarithm at each actual root prime. -/
theorem pilotMarkedLogTick_upper {prime : ℕ} (member : prime ∈ rootPrimes 79) :
    Real.log (prime : ℝ) * ((prime : ℝ) - 2) / ((prime : ℝ) - 3) ≤
      (pilotMarkedLogTick prime : ℝ) / 100000000 := by
  obtain ⟨large, scale, checked⟩ := of_decide_eq_true
    (List.all_eq_true.mp pilotMarkedLogTicks_checked prime member)
  have logUpper := (ordinaryRationalLog_sound scale 20).2
  have primeLarge : (3 : ℝ) < prime := by exact_mod_cast large
  have passed :
      ((ordinaryRationalLog prime prime.log2 20).2 : ℝ) * ((prime : ℝ) - 2) / ((prime : ℝ) - 3) ≤
        (pilotMarkedLogTick prime : ℝ) / 100000000 := by
    have lifted : (( (ordinaryRationalLog prime prime.log2 20).2 * ((prime : ℚ) - 2) /
        ((prime : ℚ) - 3) : ℚ) : ℝ) ≤
        (((pilotMarkedLogTick prime : ℚ) / 100000000 : ℚ) : ℝ) := by
      exact_mod_cast checked
    push_cast at lifted
    exact lifted
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right logUpper (show 0 ≤ (prime : ℝ) - 2 by linarith))
    (show 0 ≤ (prime : ℝ) - 3 by linarith)).trans passed

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedFirstBandLog73 :
    markedGateLogMoment 73 3813756621 pilotMarkedLogTick = 1950570024941711553721146358371031449600 := by
  unfold markedGateLogMoment
  rw [pilotRootPrimes73]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedFirstBandLog79 :
    markedGateLogMoment 79 3803173215 pilotMarkedLogTick = 189406290543907123661023067270346178560000 := by
  unfold markedGateLogMoment
  rw [pilotRootPrimes79]
  decide +kernel

#print axioms pilotMarkedLogTick_upper
#print axioms pilotMarkedFirstBandLog73
#print axioms pilotMarkedFirstBandLog79

end UnifiedSievePilot
