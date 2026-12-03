import SwitchedLongErrorProfile
import SwitchedLongTwoGateError
import SwitchedLongShortCompanion
import SwitchedRadialFrozenKernel

namespace UnifiedSievePilot

open Real Set Finset MeasureTheory ChenSections.MiddleRevised

noncomputable section

/-- The open and closed prime-interval estimates used by the quartic layer cake. -/
structure SwitchedLongPrimeDiscrepancy : Prop where
  open_window : ∀ {gate right : ℝ}, 14.8905 ≤ gate → gate ≤ right →
    pilotLongReciprocalMass (exp gate) (exp right) ≤ log right - log gate + switchedLongDiscrepancyCharge gate
  closed_window : ∀ {gate left right : ℝ}, 14.8905 ≤ gate → gate < left → left ≤ right →
    pilotLongReciprocalMassClosed (exp left) (exp right) ≤ log right - log left + switchedLongDiscrepancyCharge gate

private theorem pilotLong_lower_gate_at_least {length gate : ℝ}
    (lengthLower : 46.43 ≤ length) (gateLower : (31 / 96) * length ≤ gate) :
    14.8905 ≤ gate := by
  linarith only [lengthLower, gateLower]

private theorem pilotLongGateStep_caps {length gate : ℝ}
    (lengthLower : 46.43 ≤ length) (gateLower : (31 / 96) * length ≤ gate) :
    0 ≤ pilotLongTwoGateStep ((31 / 96) * length) ((65 / 192) * length) 0.000093 0.0000796 gate ∧
    switchedLongDiscrepancyCharge gate ≤
      pilotLongTwoGateStep ((31 / 96) * length) ((65 / 192) * length) 0.000093 0.0000796 gate := by
  unfold pilotLongTwoGateStep
  split
  · exact ⟨by norm_num, (switchedLongDiscrepancyCharge_antitone
      (by norm_num : 0 < (31 / 96) * (46.43 : ℝ)) (by linarith only [lengthLower, gateLower])).trans
      switchedPilot_longDiscrepancyCharge_first⟩
  · rename_i afterMiddle
    push Not at afterMiddle
    exact ⟨by norm_num, (switchedLongDiscrepancyCharge_antitone
      (by norm_num : 0 < ((31 / 96 + 65 / 192) / 2) * (46.43 : ℝ))
      (by linarith only [lengthLower, afterMiddle])).trans switchedPilot_longDiscrepancyCharge_second⟩

/-- Two directed bounds valid on the halves of the moving gate window. -/
structure SwitchedLongPrimeWindowBounds (firstError secondError : ℝ) : Prop where
  first_nonneg : 0 ≤ firstError
  second_nonneg : 0 ≤ secondError
  open_window : ∀ {length gate right : ℝ}, 46.43 ≤ length → (31 / 96) * length ≤ gate →
    gate ≤ right → right ≤ 27.5 → pilotLongReciprocalMass (exp gate) (exp right) ≤ log right - log gate +
      pilotLongTwoGateStep ((31 / 96) * length) ((65 / 192) * length) firstError secondError gate
  closed_window : ∀ {length gate left right : ℝ}, 46.43 ≤ length → (31 / 96) * length ≤ gate →
    gate < left → left ≤ right → right ≤ 27.5 →
      pilotLongReciprocalMassClosed (exp left) (exp right) ≤ log right - log left +
      pilotLongTwoGateStep ((31 / 96) * length) ((65 / 192) * length) firstError secondError gate

theorem switchedLongPrimeWindowBounds_of_profile (profile : SwitchedLongPrimeDiscrepancy) :
    SwitchedLongPrimeWindowBounds 0.000093 0.0000796 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro length gate right lengthLower gateLower ordered _
    exact (profile.open_window (pilotLong_lower_gate_at_least lengthLower gateLower) ordered).trans
      (add_le_add le_rfl (pilotLongGateStep_caps lengthLower gateLower).2)
  · intro length gate left right lengthLower gateLower firstOrder secondOrder _
    exact (profile.closed_window (pilotLong_lower_gate_at_least lengthLower gateLower)
      firstOrder secondOrder).trans (add_le_add le_rfl (pilotLongGateStep_caps lengthLower gateLower).2)

private theorem pilotLong_companion_bounds {length short gate : ℝ}
    (lengthPositive : 0 < length) (lengthUpper : length ≤ 46.67)
    (shortPositive : 0 ≤ short) (gateLower : (31 / 96) * length ≤ gate)
    (support : gate ≤ length - short - (31 / 96) * length) :
    log (length - short - (31 / 96) * length) - log gate ≤ switchedLongCompanion short := by
  have gatePositive : 0 < gate := (mul_pos (by norm_num) lengthPositive).trans_le gateLower
  have boundGate : (31 / 96) * length ≤ length - short - (31 / 96) * length := gateLower.trans support
  rw [← log_div (gatePositive.trans_le support).ne' gatePositive.ne']
  unfold switchedLongCompanion
  apply log_le_log (div_pos (gatePositive.trans_le support) gatePositive)
  have point : (length - short - (31 / 96) * length) / ((31 / 96) * length) ≤
      ((1 - 31 / 96) * (46.67 : ℝ) - short) / ((31 / 96) * 46.67) := by
    apply (div_le_div_iff₀ (mul_pos (by norm_num) lengthPositive) (by norm_num)).mpr
    nlinarith only [mul_nonneg shortPositive (sub_nonneg.mpr lengthUpper)]
  exact ((div_le_div_of_nonneg_left (gatePositive.trans_le support).le
    (mul_pos (by norm_num) lengthPositive) gateLower).trans point).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num))

/-- Sharp prime columns at the largest possible supported upper endpoint, with
the two window errors paid independently. -/
theorem switchedPilot_sharpLongColumns_le {firstError secondError : ℝ}
    (primeDiscrepancy : SwitchedLongPrimeWindowBounds firstError secondError)
    {length short firstGate secondGate : ℝ}
    (lengthLower : 46.43 ≤ length) (lengthUpper : length ≤ 46.67)
    (shortLower : (3 / 32) * 46.43 ≤ short)
    (firstLower : (31 / 96) * length ≤ firstGate) (secondLower : (31 / 96) * length ≤ secondGate)
    (firstSupport : firstGate ≤ length - short - (31 / 96) * length)
    (secondSupport : secondGate ≤ length - short - (31 / 96) * length) :
    let cap := length - short - (31 / 96) * length
    let step := pilotLongTwoGateStep ((31 / 96) * length) ((65 / 192) * length) firstError secondError
    pilotLongSharpPrimeColumns length (length - short) firstGate cap secondGate cap ≤
      switchedLongContinuousColumns length (length - short) firstGate cap secondGate cap +
      (4 / 27) * ((step firstGate + step secondGate) * switchedLongCompanion short +
        step firstGate * step secondGate) := by
  dsimp only
  let cap := length - short - (31 / 96) * length
  let step := pilotLongTwoGateStep ((31 / 96) * length) ((65 / 192) * length) firstError secondError
  have lengthPositive : 0 < length := by linarith only [lengthLower]
  have lengthLarge : 25 / 12 < length := by linarith only [lengthLower]
  have shortPositive : 0 ≤ short := by linarith only [shortLower]
  have capUpper : cap ≤ 27.5 := by dsimp [cap]; linarith only [shortLower, lengthUpper]
  have firstStart := pilotLong_lower_gate_at_least lengthLower firstLower
  have secondStart := pilotLong_lower_gate_at_least lengthLower secondLower
  have firstPos : 0 < firstGate := by linarith only [firstStart]
  have secondPos : 0 < secondGate := by linarith only [secondStart]
  have stepNonneg (z : ℝ) : 0 ≤ step z := by
    unfold step pilotLongTwoGateStep
    split
    · exact primeDiscrepancy.first_nonneg
    · exact primeDiscrepancy.second_nonneg
  have firstNonneg := stepNonneg firstGate
  have secondNonneg := stepNonneg secondGate
  have columnEstimate := pilotLongQuarticDoublePrimeColumn_sub_integral_le
    (center := length - short) (firstUpper := cap) (secondUpper := cap)
    lengthLarge firstPos secondPos firstNonneg secondNonneg
    (fun h₁ h₂ h₃ => primeDiscrepancy.closed_window lengthLower firstLower h₁ h₂ (h₃.trans capUpper))
    (fun h₁ h₂ => primeDiscrepancy.open_window lengthLower firstLower h₁ (h₂.trans capUpper))
    (fun h₁ h₂ h₃ => primeDiscrepancy.closed_window lengthLower secondLower h₁ h₂ (h₃.trans capUpper))
    (fun h₁ h₂ => primeDiscrepancy.open_window lengthLower secondLower h₁ (h₂.trans capUpper))
    firstSupport secondSupport
  have longMass := (primeDiscrepancy.open_window lengthLower secondLower secondSupport capUpper).trans
    (add_le_add (pilotLong_companion_bounds lengthPositive lengthUpper shortPositive secondLower secondSupport) le_rfl)
  have continuousMass := pilotLong_companion_bounds lengthPositive lengthUpper shortPositive firstLower firstSupport
  have payment := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left longMass firstNonneg)
      (mul_le_mul_of_nonneg_left continuousMass secondNonneg)) (show (0 : ℝ) ≤ 4 / 27 by norm_num)
  have replacement := columnEstimate.trans payment
  simp_rw [Finset.sum_div] at replacement
  change pilotLongSharpPrimeColumns length (length - short) firstGate cap secondGate cap -
    switchedLongContinuousColumns length (length - short) firstGate cap secondGate cap ≤ _ at replacement
  change _ ≤ _ + (4 / 27) * ((step firstGate + step secondGate) * switchedLongCompanion short + step firstGate * step secondGate)
  have rhs : (4 / 27) * (step firstGate * (switchedLongCompanion short + step secondGate) +
      step secondGate * switchedLongCompanion short) =
      (4 / 27) * ((step firstGate + step secondGate) * switchedLongCompanion short +
        step firstGate * step secondGate) := by ring
  rw [rhs] at replacement
  linarith only [replacement]

#print axioms switchedPilot_sharpLongColumns_le

end

end UnifiedSievePilot
