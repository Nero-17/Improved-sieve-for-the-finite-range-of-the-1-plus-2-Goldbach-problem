import RevisedWideShortPrincipalFubini
import SprintTailSwitchedRadialReciprocal

namespace ChenSections.SectionFour

open UnifiedSievePilot (sprintTailRadialReciprocalFee sprintTailRadialReciprocalFee_nonneg
  sprintTailRadial_reciprocalClosed_le sprintTailRadial_shortFee_scaled)
open Filter MeasureTheory Set Real ChenSections.MiddleRevised
open scoped Classical NNReal Topology

noncomputable section

private def closedShortPrimeLogMeasure (lower upper : ℝ) : Measure ℝ :=
  longColumnAtomicMeasure ((Finset.Icc ⌈exp lower⌉₊ ⌊exp upper⌋₊).filter Nat.Prime)
    (fun prime => log (prime : ℝ)) (fun prime => (prime : ℝ≥0)⁻¹)

private theorem closedShortPrimeLogMeasure_indices {lower upper left right : ℝ}
    (leftAbove : lower ≤ left) (rightBelow : right ≤ upper) :
    ((Finset.Icc ⌈exp lower⌉₊ ⌊exp upper⌋₊).filter Nat.Prime).filter
      (fun prime : ℕ => log (prime : ℝ) ∈ Icc left right) =
        (Finset.Icc ⌈exp left⌉₊ ⌊exp right⌋₊).filter Nat.Prime := by
  ext prime
  by_cases isPrime : prime.Prime
  · have primePositive : 0 < (prime : ℝ) := Nat.cast_pos.mpr isPrime.pos
    simp only [Finset.mem_filter, isPrime, and_true, mem_Icc, Finset.mem_Icc, Nat.ceil_le,
      Nat.le_floor_iff (exp_pos upper).le, Nat.le_floor_iff (exp_pos right).le,
      le_log_iff_exp_le primePositive, log_le_iff_le_exp primePositive]
    exact and_iff_right_of_imp fun member =>
      ⟨(exp_le_exp.mpr leftAbove).trans member.1, member.2.trans (exp_le_exp.mpr rightBelow)⟩
  · simp [isPrime]

private theorem integral_closedShortPrimeLogMeasure_Icc (weight : ℝ → ℝ) {lower upper : ℝ} :
    (∫ u in Icc lower upper, weight u ∂closedShortPrimeLogMeasure lower upper) =
      upperClosedShortPrimeColumn weight lower upper := by
  rw [closedShortPrimeLogMeasure, integral_longColumnAtomicMeasure _ _ _ _ measurableSet_Icc,
    upperClosedShortPrimeColumn]
  apply Finset.sum_congr
  · ext prime
    simpa only [Finset.mem_filter] using Finset.ext_iff.mp
      (closedShortPrimeLogMeasure_indices (lower := lower) (upper := upper) le_rfl le_rfl) prime
  · intro prime _
    simp only [NNReal.coe_inv, NNReal.coe_natCast, div_eq_mul_inv, mul_comm]

private theorem closedShortPrimeLogMeasure_real_Icc {lower upper left right : ℝ}
    (leftAbove : lower ≤ left) (rightBelow : right ≤ upper) :
    (closedShortPrimeLogMeasure lower upper).real (Icc left right) =
      sprintTailSwitchedReciprocalMassClosed (exp left) (exp right) := by
  rw [closedShortPrimeLogMeasure, longColumnAtomicMeasure_real, sprintTailSwitchedReciprocalMassClosed]
  apply Finset.sum_congr
  · ext prime
    simpa only [Finset.mem_filter] using Finset.ext_iff.mp
      (closedShortPrimeLogMeasure_indices leftAbove rightBelow) prime
  · intro prime _
    simp only [NNReal.coe_inv, NNReal.coe_natCast, one_div]

private theorem upperShortDiagonalWeight_antitone {length radius gate : ℝ}
    (lengthPositive : 0 < length) (gateLower : upperShortLongGate ≤ gate) (radiusLe : radius ≤ 1) :
    AntitoneOn (upperShortDiagonalWeight length radius gate) (Ici (upperShortStart length)) := by
  have gatePositive : 0 < gate := (by norm_num [upperShortLongGate] : 0 < upperShortLongGate).trans_le gateLower
  have gateGeometry : 1 - upperShortAlpha ≤ 3 * gate := by
    norm_num [upperShortAlpha, upperShortLongGate] at gateLower ⊢
    linarith only [gateLower]
  have argumentUpper {u : ℝ} (above : u ∈ Ici (upperShortStart length)) :
      (radius - u / length - 2 * gate) / gate ∈ Iic (1 : ℝ) := by
    have alphaLe : upperShortAlpha ≤ u / length := (le_div_iff₀ lengthPositive).mpr above
    exact (div_le_iff₀ gatePositive).mpr (by linarith only [alphaLe, radiusLe, gateGeometry])
  intro left leftAbove right rightAbove ordered
  have argumentOrder : (radius - right / length - 2 * gate) / gate ≤
      (radius - left / length - 2 * gate) / gate := by
    have quotientOrder := div_le_div_of_nonneg_right ordered lengthPositive.le
    exact div_le_div_of_nonneg_right (by linarith only [quotientOrder]) gatePositive.le
  simp only [upperShortDiagonalWeight, longGateDensity_diagonal_eq_radialKernel gatePositive]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (radialKernel_monotoneOn (argumentUpper rightAbove) (argumentUpper leftAbove) argumentOrder)
    gatePositive.le) (by norm_num)

private theorem upperShortDiagonalWeight_at_start_le_third {length radius gate : ℝ}
    (lengthPositive : 0 < length) (gateLower : upperShortLongGate ≤ gate)
    (gateUpper : gate ≤ 65 / 192) (radiusLe : radius ≤ 1) :
    upperShortDiagonalWeight length radius gate (upperShortStart length) ≤ 1 / 3 := by
  have logBound : upperShortV ≤ 0.6 := by
    unfold upperShortV upperShortAlpha upperShortLongGate
    apply (log_le_iff_le_exp (by norm_num)).mpr
    have series := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.6 by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at series
    linarith only [series]
  refine (upperShortDiagonalWeight_at_start_le lengthPositive gateLower gateUpper radiusLe).trans ?_
  refine (div_le_div_of_nonneg_right logBound (by norm_num [upperShortAlpha])).trans ?_
  norm_num [upperShortAlpha]

private theorem upperClosedShortDiagonalError_le_of_interval_discrepancy
    {length radius gate intervalError : ℝ} (lengthPositive : 0 < length)
    (radiusLe : radius ≤ 1) (gateIn : gate ∈ Icc (31 / 96 : ℝ) (65 / 192))
    (chargeNonnegative : 0 ≤ intervalError)
    (discrepancy : ∀ {left right : ℝ}, upperShortStart length ≤ left → left ≤ right →
      right ≤ upperShortFinish length radius gate →
      sprintTailSwitchedReciprocalMassClosed (exp left) (exp right) ≤ log right - log left + intervalError) :
    upperClosedShortDiagonalError length radius gate ≤ (1 / 3) * intervalError := by
  let lower := upperShortStart length
  let upper := upperShortFinish length radius gate
  have lowerPositive : 0 < lower := mul_pos (by norm_num [upperShortAlpha]) lengthPositive
  have gatePositive : 0 < gate := lt_of_lt_of_le (by norm_num) gateIn.1
  have finitePrime : closedShortPrimeLogMeasure lower upper (Icc lower upper) ≠ ⊤ :=
    longColumnAtomicMeasure_ne_top _ _ _ _
  have continuousWeight : Continuous (upperShortDiagonalWeight length radius gate) :=
    ((longGateDensity_continuous gatePositive gatePositive).comp
      (continuous_const.sub (continuous_id.div_const length))).div_const 4
  have decreasing := upperShortDiagonalWeight_antitone lengthPositive gateIn.1 radiusLe
  have bounded {u : ℝ} (member : u ∈ Icc lower upper) : upperShortDiagonalWeight length radius gate u ≤ 1 / 3 :=
    (decreasing (show lower ∈ Ici lower from mem_Ici.mpr le_rfl) (mem_Ici.mpr member.1) member.1).trans
      (upperShortDiagonalWeight_at_start_le_third lengthPositive gateIn.1 gateIn.2 radiusLe)
  have levels (height : ℝ) : OrdConnected
      ({u | height ≤ upperShortDiagonalWeight length radius gate u} ∩ Icc lower upper) := by
    constructor
    intro left leftMember right rightMember u between
    have fromStart := leftMember.2.1.trans between.1
    exact ⟨rightMember.1.trans (decreasing (mem_Ici.mpr fromStart) (mem_Ici.mpr rightMember.2.1) between.2),
      ⟨fromStart, between.2.trans rightMember.2.2⟩⟩
  have intervals {left right : ℝ} (ordered : left ≤ right) (subset : Icc left right ⊆ Icc lower upper) :
      (closedShortPrimeLogMeasure lower upper).real (Icc left right) ≤
        longColumnReciprocalMeasure.real (Icc left right) + intervalError := by
    have leftAbove := (subset ⟨le_rfl, ordered⟩).1
    have rightBelow := (subset ⟨ordered, le_rfl⟩).2
    rw [closedShortPrimeLogMeasure_real_Icc leftAbove rightBelow,
      longColumnReciprocalMeasure_real_Icc (lowerPositive.trans_le leftAbove) ordered]
    exact discrepancy leftAbove ordered rightBelow
  have comparison := integral_Icc_sub_le_of_closed_interval_discrepancy finitePrime
    (longColumnReciprocalMeasure_Icc_ne_top lowerPositive) continuousWeight (by norm_num : (0 : ℝ) ≤ 1 / 3)
    chargeNonnegative (fun _ _ => upperShortDiagonalWeight_nonneg gatePositive)
    (fun _ member => bounded member) (fun height _ => levels height) intervals
  rw [integral_closedShortPrimeLogMeasure_Icc, integral_longColumnReciprocalMeasure _ measurableSet_Icc
    (fun _ member => lowerPositive.trans_le member.1), integral_Icc_eq_integral_Ioc] at comparison
  exact comparison


theorem upperSwitch_late_shortReplacement [GeneralizedRiemannHypothesis] {length : ℝ}
    (lengthLower : 280 ≤ length) :
    upperSwitchWideContinuousPrimePrincipal length ≤
      6 * (∫ v in Ioi (0 : ℝ), quarticRadialDensity length v * upperSwitchRadialB (1 - v / length)) +
        0.018033 / length := by
  apply upperSwitch_shortReplacement_of_closedDiagonalError (by linarith only [lengthLower])
  intro radius radiusLe gate gateIn
  have lengthPositive : 0 < length := by linarith only [lengthLower]
  have cutoffLower : (26 : ℝ) ≤ 0.093 * length := by linarith only [lengthLower]
  have cutoffBelow : 0.093 * length < upperShortStart length := by
    unfold upperShortStart upperShortAlpha
    linarith only [lengthLower]
  have errorBound := upperClosedShortDiagonalError_le_of_interval_discrepancy lengthPositive radiusLe gateIn
    (sprintTailRadialReciprocalFee_nonneg (by linarith only [cutoffLower]))
    (fun leftAbove ordered _ => sprintTailRadial_reciprocalClosed_le cutoffLower
      (cutoffBelow.trans_le leftAbove) ordered)
  calc
    _ ≤ length * ((1 / 3) * sprintTailRadialReciprocalFee (0.093 * length)) :=
      mul_le_mul_of_nonneg_left errorBound lengthPositive.le
    _ = (1 / 3) * (length * sprintTailRadialReciprocalFee (0.093 * length)) := by ring
    _ ≤ _ := by linarith only [sprintTailRadial_shortFee_scaled lengthLower]

#print axioms upperSwitch_late_shortReplacement

end

end ChenSections.SectionFour
