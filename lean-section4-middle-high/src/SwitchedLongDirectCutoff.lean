import SwitchedLongSharpPayment
import ChenSections.MiddleRevisedReciprocalTail

namespace UnifiedSievePilot

open Real Set Finset ChenSections.MiddleRevised

noncomputable section

/-- The signed theta input on the finite interval required by the direct 10⁹ cutoff. -/
def SwitchedLongFiniteTheta : Prop :=
  ∀ x : ℝ, 2500000 ≤ x → x ≤ 1000000000 →
    0 ≤ x - Chebyshev.theta x ∧ x - Chebyshev.theta x ≤ 1.95 * sqrt x

/-- The exact theta estimate needed only on the analytic side of the cutoff. -/
def SwitchedLongHighTheta : Prop :=
  ∀ x : ℝ, 1000000000 ≤ x → x ≤ 1000000000000 →
    |Chebyshev.theta x - x| ≤ sqrt x * log x ^ 2 / (8 * π)

private theorem cutoff_left_payment (finite : SwitchedLongFiniteTheta)
    {left : ℝ} (lower : 2500000 ≤ left) (upper : left ≤ 1000000000) :
    -reciprocalKernel left * (Chebyshev.theta left - left) ≤ 1.95 / (log left * sqrt left) := by
  have positive : 0 < left := by linarith
  have logPos : 0 < log left := log_pos (by linarith)
  have coefficientNonneg : 0 ≤ reciprocalKernel left := by unfold reciprocalKernel; positivity
  have bound := mul_le_mul_of_nonneg_left (finite left lower upper).2 coefficientNonneg
  calc
    _ = reciprocalKernel left * (left - Chebyshev.theta left) := by ring
    _ ≤ reciprocalKernel left * (1.95 * sqrt left) := bound
    _ = (1.95 * sqrt left) / (left * log left) := by unfold reciprocalKernel; ring
    _ = _ := by
      apply (div_eq_div_iff (by positivity : left * log left ≠ 0)
        (by positivity : log left * sqrt left ≠ 0)).2
      rw [show (1.95 * sqrt left) * (log left * sqrt left) =
        (1.95 * log left) * (sqrt left * sqrt left) by ring, mul_self_sqrt positive.le]
      ring

private theorem cutoff_sqrt_exp (t : ℝ) : sqrt (exp t) = exp (t / 2) := by
  rw [sqrt_eq_rpow, rpow_def_of_pos (exp_pos t), log_exp]
  congr 1
  ring

private theorem cutoff_finitePayment_log (t : ℝ) :
    1.95 / (log (exp t) * sqrt (exp t)) = 1.95 * exp (-t / 2) / t := by
  rw [log_exp, cutoff_sqrt_exp, show -t / 2 = -(t / 2) by ring, exp_neg]
  rw [← div_eq_mul_inv (1.95 : ℝ), div_div, mul_comm t (exp (t / 2))]

private theorem cutoff_tailPayment_log (t coefficient : ℝ) :
    (coefficient * log (exp t) + 6) / (8 * π * sqrt (exp t)) =
      (coefficient * t + 6) * exp (-t / 2) / (8 * π) := by
  rw [log_exp, cutoff_sqrt_exp, show -t / 2 = -(t / 2) by ring, exp_neg]
  rw [← div_eq_mul_inv (coefficient * t + 6), div_div, mul_comm (8 * π) (exp (t / 2))]

private theorem cutoff_logTail {coefficient : ℝ} (coefficientPos : 0 ≤ coefficient) :
    (coefficient * log (1000000000 : ℝ) + 6) / (8 * π * sqrt 1000000000) ≤
      (coefficient * 20.727 + 6) * 0.000031623 / (8 * 3.141) := by
  have logBound : log (1000000000 : ℝ) ≤ 20.727 := by
    have upper : log (10 : ℝ) ≤ 2.303 := switchedPilot_longLogTen.2
    rw [show (1000000000 : ℝ) = 10 ^ (9 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith
  have rootBound : (sqrt (1000000000 : ℝ))⁻¹ ≤ 0.000031623 := by
    apply (inv_le_comm₀ (by positivity) (by positivity)).mp
    exact (le_sqrt (by positivity) (by positivity)).mpr (by norm_num)
  have logPos : 0 ≤ log (1000000000 : ℝ) := log_nonneg (by norm_num)
  have piBound : (3.141 : ℝ) ≤ π := by linarith only [Real.pi_gt_d6]
  rw [← div_div, div_right_comm, div_eq_mul_inv]
  have numerator := mul_le_mul
    (add_le_add (mul_le_mul_of_nonneg_left logBound coefficientPos) le_rfl) rootBound
    (by positivity : 0 ≤ (sqrt (1000000000 : ℝ))⁻¹)
    (by positivity : 0 ≤ coefficient * (20.727 : ℝ) + 6)
  exact (div_le_div_of_nonneg_right numerator (show (0 : ℝ) ≤ 8 * π by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (mul_le_mul_of_nonneg_left piBound (by norm_num)))

private theorem cutoff_open_window
    (finite : SwitchedLongFiniteTheta) (analytic : SwitchedLongHighTheta)
    {gate left right budget : ℝ}
    (start : 0 < gate) (above : gate ≤ left) (before : left ≤ right)
    (physicalStart : 2500000 ≤ exp left) (physicalEnd : exp right ≤ 1000000000000)
    (finiteBudget : 1.95 * exp (-gate / 2) / gate + (2 * 20.727 + 6) * 0.000031623 / (8 * 3.141) ≤ budget)
    (analyticBudget : (3 * 20.727 + 6) * 0.000031623 / (8 * 3.141) ≤ budget) :
    pilotLongReciprocalMass (exp left) (exp right) ≤ log right - log left + budget := by
  have oneLt : 1 < exp left := by linarith
  have logCoords (charge : ℝ) :
      log (log (exp right)) - log (log (exp left)) + charge = log right - log left + charge := by
    rw [log_exp, log_exp]
  have beforeExp := exp_le_exp.mpr before
  change reciprocalPrimeMass (exp left) (exp right) ≤ _
  by_cases beforeCutoff : exp left < 1000000000
  · have finiteLeft := cutoff_left_payment finite physicalStart beforeCutoff.le
    have finiteUpper : ∀ x ∈ Set.Icc (exp left) (1000000000 : ℝ), Chebyshev.theta x ≤ x := fun x hx =>
      sub_nonneg.mp (finite x (physicalStart.trans hx.1) hx.2).1
    have budgetBound : 1.95 / (log (exp left) * sqrt (exp left)) +
        (2 * log (1000000000 : ℝ) + 6) / (8 * π * sqrt 1000000000) ≤ budget := by
      rw [cutoff_finitePayment_log]
      exact (add_le_add (finite_reciprocal_charge_antitone start above)
        (cutoff_logTail (coefficient := 2) (by norm_num))).trans finiteBudget
    rcases le_or_gt (exp right) (1000000000 : ℝ) with rightBefore | rightAfter
    · have mass := reciprocalPrimeMass_le_of_theta_le_self oneLt beforeExp
        (fun x hx => finiteUpper x ⟨hx.1, hx.2.trans rightBefore⟩) finiteLeft
      have crossingNonneg : 0 ≤ (2 * log (1000000000 : ℝ) + 6) / (8 * π * sqrt 1000000000) := by positivity
      rw [logCoords] at mass
      linarith only [mass, budgetBound, crossingNonneg]
    · have mass := reciprocalPrimeMass_le_of_theta_crossing oneLt beforeCutoff.le rightAfter.le
        finiteUpper (fun x hx => analytic x hx.1 (hx.2.trans physicalEnd)) finiteLeft
      rw [logCoords] at mass
      linarith only [mass, budgetBound]
  · have leftHigh := le_of_not_gt beforeCutoff
    have highLog := log_le_log (by norm_num : (0 : ℝ) < 1000000000) leftHigh
    rw [log_exp] at highLog
    have charge : (3 * log (exp left) + 6) / (8 * π * sqrt (exp left)) ≤ budget := by
      have order := schoenfeld_reciprocal_charge_antitone (log_nonneg (by norm_num)) highLog
      rw [← cutoff_tailPayment_log left 3, ← cutoff_tailPayment_log (log 1000000000) 3,
        exp_log (by norm_num : (0 : ℝ) < 1000000000)] at order
      exact order.trans ((cutoff_logTail (coefficient := 3) (by norm_num)).trans analyticBudget)
    have mass := reciprocalPrimeMass_le_of_schoenfeld oneLt beforeExp
      (fun x hx => analytic x (leftHigh.trans hx.1) (hx.2.trans physicalEnd))
    rw [logCoords] at mass
    linarith only [mass, charge]

private theorem cutoff_first_physical :
    (3200000 : ℝ) ≤ exp ((31 / 96) * (46.43 : ℝ)) := by
  let gate : ℝ := (31 / 96) * 46.43
  have identity : exp gate * exp (-gate / 2) ^ 2 = 1 := by
    rw [pow_two, ← exp_add, ← exp_add]
    rw [show gate + (-gate / 2 + -gate / 2) = 0 by ring, exp_zero]
  have exponential : exp (-gate / 2) ≤ 0.00055502 := switchedPilot_longGateExpFirst
  have multiplied := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le exponential 2) (exp_pos gate).le
  rw [identity] at multiplied
  change _ ≤ exp gate
  exact (show (3200000 : ℝ) ≤ 1 / (0.00055502 : ℝ) ^ 2 by norm_num).trans
    ((div_le_iff₀ (show 0 < (0.00055502 : ℝ) ^ 2 by norm_num)).mpr multiplied)

private theorem cutoff_physical_end {right : ℝ} (rightBound : right ≤ 27.5) :
    exp right ≤ 1000000000000 := by
  rw [← le_log_iff_exp_le (by norm_num : 0 < (1000000000000 : ℝ))]
  have lower := switchedPilot_longLogTen.1
  rw [show (1000000000000 : ℝ) = 10 ^ (12 : ℕ) by norm_num, Real.log_pow]
  norm_num
  linarith only [rightBound, lower]

private theorem cutoff_closed_open {left right : ℝ} (physicalStart : 3200000 ≤ exp left) :
    pilotLongReciprocalMassClosed (exp left) (exp right) ≤
      pilotLongReciprocalMass (exp left) (exp right) + 0.00000032 := by
  classical
  let smallest := ⌊exp left⌋₊
  let openPrimes := (Finset.Ioc smallest ⌊exp right⌋₊).filter Nat.Prime
  have subset : (Finset.Icc ⌈exp left⌉₊ ⌊exp right⌋₊).filter Nat.Prime ⊆ insert smallest openPrimes := by
    intro q member
    obtain ⟨bounds, prime⟩ := Finset.mem_filter.mp member
    obtain ⟨lower, upper⟩ := Finset.mem_Icc.mp bounds
    have above : smallest ≤ q :=
      (Nat.floor_le_floor (Nat.le_ceil (exp left))).trans (by simpa using lower)
    rcases lt_or_eq_of_le above with strictly | atFloor
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨strictly, upper⟩, prime⟩)
    · exact Finset.mem_insert.mpr (Or.inl atFloor.symm)
  have notMember : smallest ∉ openPrimes := fun member =>
    (lt_irrefl _) (Finset.mem_Ioc.mp (Finset.mem_filter.mp member).1).1
  have lowerNat : 3200000 ≤ smallest := (Nat.le_floor_iff (exp_pos _).le).mpr (by exact_mod_cast physicalStart)
  have lowerReal : (3200000 : ℝ) ≤ smallest := by exact_mod_cast lowerNat
  have reciprocal : (1 : ℝ) / (smallest : ℝ) ≤ 0.00000032 :=
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3200000) lowerReal).trans (by norm_num)
  unfold pilotLongReciprocalMassClosed pilotLongReciprocalMass
  calc
    _ ≤ ∑ q ∈ insert smallest openPrimes, (1 : ℝ) / q :=
      sum_le_sum_of_subset_of_nonneg subset (fun q _ _ => by positivity)
    _ = (1 : ℝ) / smallest + ∑ q ∈ openPrimes, (1 : ℝ) / q :=
      Finset.sum_insert notMember
    _ ≤ _ := by
      change (1 : ℝ) / smallest + (∑ q ∈ openPrimes, (1 : ℝ) / q) ≤
        (∑ q ∈ openPrimes, (1 : ℝ) / q) + 0.00000032
      linarith only [reciprocal]

private theorem cutoff_moving_gate {left right length gate : ℝ}
    (finite : SwitchedLongFiniteTheta) (analytic : SwitchedLongHighTheta)
    (lengthLower : 46.43 ≤ length) (gateLower : (31 / 96) * length ≤ gate)
    (gateLeft : gate ≤ left) (before : left ≤ right) (rightBound : right ≤ 27.5) :
    pilotLongReciprocalMass (exp left) (exp right) + 0.00000032 ≤ log right - log left +
      pilotLongTwoGateStep ((31 / 96) * length) ((65 / 192) * length) 0.0001323 0.0001189 gate := by
  have physicalStart : (3200000 : ℝ) ≤ exp left :=
    cutoff_first_physical.trans (exp_le_exp.mpr (by linarith only [lengthLower, gateLower, gateLeft]))
  have lower : (2500000 : ℝ) ≤ exp left := (by norm_num : (2500000 : ℝ) ≤ 3200000).trans physicalStart
  unfold pilotLongTwoGateStep
  split
  · have finiteBudget : 1.95 * exp (-((31 / 96) * (46.43 : ℝ)) / 2) / ((31 / 96) * (46.43 : ℝ)) +
        (2 * 20.727 + 6) * 0.000031623 / (8 * 3.141) ≤ 0.00013198 := by
      exact (add_le_add
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left switchedPilot_longGateExpFirst (by norm_num : (0 : ℝ) ≤ 1.95))
          (by norm_num))
        (le_refl _)).trans (by norm_num)
    have estimate := cutoff_open_window finite analytic
      (by norm_num : 0 < (31 / 96) * (46.43 : ℝ))
      (by linarith only [lengthLower, gateLower, gateLeft]) before lower (cutoff_physical_end rightBound)
      finiteBudget (by norm_num)
    linarith only [estimate]
  · rename_i afterMiddle
    push Not at afterMiddle
    have finiteBudget : 1.95 * exp (-(((31 / 96 + 65 / 192) / 2) * (46.43 : ℝ)) / 2) /
        (((31 / 96 + 65 / 192) / 2) * (46.43 : ℝ)) +
        (2 * 20.727 + 6) * 0.000031623 / (8 * 3.141) ≤ 0.00011858 := by
      exact (add_le_add
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left switchedPilot_longGateExpSecond (by norm_num : (0 : ℝ) ≤ 1.95))
          (by norm_num))
        (le_refl _)).trans (by norm_num)
    have estimate := cutoff_open_window finite analytic
      (by norm_num : 0 < ((31 / 96 + 65 / 192) / 2) * (46.43 : ℝ))
      (by linarith only [lengthLower, afterMiddle, gateLeft]) before lower (cutoff_physical_end rightBound)
      finiteBudget (by norm_num)
    linarith only [estimate]

theorem switchedPilot_directLongWindowBounds
    (finite : SwitchedLongFiniteTheta) (analytic : SwitchedLongHighTheta) :
    SwitchedLongPrimeWindowBounds 0.0001323 0.0001189 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro length gate right lengthLower gateLower before rightBound
    have estimate := cutoff_moving_gate finite analytic lengthLower gateLower le_rfl before rightBound
    linarith only [estimate]
  · intro length gate left right lengthLower gateLower gateLeft before rightBound
    have physicalStart : (3200000 : ℝ) ≤ exp left :=
      cutoff_first_physical.trans (exp_le_exp.mpr (by linarith only [lengthLower, gateLower, gateLeft]))
    exact (cutoff_closed_open physicalStart).trans
      (cutoff_moving_gate finite analytic lengthLower gateLower gateLeft.le before rightBound)

theorem switchedPilot_directLongFeeArithmetic :
    (0.883 : ℝ) * 10.372 * (2 * 0.0001256 * 0.53956 + 0.0001256 ^ 2 * 1.345) ≤ 0.001242 := by
  norm_num

theorem switchedPilot_directLongCollisionArithmetic :
    (0.883 : ℝ) * (0.326553 + 10.372 * (2 * 0.0001256 * 0.5922 + 0.0001256 ^ 2)) *
      0.002066885 ≤ 0.000599 := by
  norm_num

#print axioms switchedPilot_directLongFeeArithmetic
#print axioms switchedPilot_directLongCollisionArithmetic
#print axioms switchedPilot_directLongWindowBounds

end

end UnifiedSievePilot
