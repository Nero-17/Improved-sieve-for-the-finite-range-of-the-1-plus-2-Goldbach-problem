import SprintCentralOrdinaryUncutHarmonic
import SprintCentralOrdinaryUncutPhysical

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

private def centralUncutSelectedPrimes : Finset ℕ := (Icc 7 199).filter Nat.Prime

private theorem centralUncutSelectedPrimes_valid :
    ∀ p ∈ centralUncutSelectedPrimes, p.Prime ∧ 2 < p ∧ p.Coprime 30 ∧ p ≤ 199 := by
  decide +kernel

private def centralUncutShiftLoss (p : ℕ) : ℝ := (2 * (2 * (p : ℝ) + (p : ℝ)^2)) / 52200 + 0.00054

private def centralUncutCorrectionRat (p : ℕ) : ℚ := (1 : ℚ) / ((p : ℚ) * ((p : ℚ) - 2))

private def centralUncutShiftLossRat (p : ℕ) : ℚ := (2 * (2 * (p : ℚ) + (p : ℚ)^2)) / 52200 + 0.00054

private theorem centralUncut_correction_cast (p : ℕ) :
    (centralUncutCorrectionRat p : ℝ) = centralUncutCorrection p := by
  unfold centralUncutCorrectionRat centralUncutCorrection
  push_cast <;> norm_num

private theorem centralUncut_shiftLoss_cast (p : ℕ) :
    (centralUncutShiftLossRat p : ℝ) = centralUncutShiftLoss p := by
  unfold centralUncutShiftLossRat centralUncutShiftLoss
  push_cast <;> norm_num

private theorem centralUncut_firstOrderPrice {radius : ℝ} (radiusLower : 52200 ≤ radius) {p : ℕ}
    (prime : CentralUncutAdmissible p) :
    (4 / 15 : ℝ) * log radius + 0.59254 - centralUncutShiftLoss p ≤
      2 * tailThirtyHarmonic (radius / (p : ℝ)) - tailThirtyHarmonic (radius / (p : ℝ)^2) := by
  have positive : 0 < radius := by linarith only [radiusLower]
  have pPositive : (0 : ℝ) < p := Nat.cast_pos.mpr prime.1.pos
  have first := (abs_le.mp (centralOrdinary_uncutHarmonic_bounds (div_pos positive pPositive))).1
  have second := (abs_le.mp (centralOrdinary_uncutHarmonic_bounds (div_pos positive (sq_pos_of_pos pPositive)))).2
  have firstError : (2 : ℝ) / (radius / (p : ℝ)) ≤ 2 * (p : ℝ) / 52200 := by
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) radiusLower
  have secondError : (2 : ℝ) / (radius / (p : ℝ)^2) ≤ 2 * (p : ℝ)^2 / 52200 := by
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) radiusLower
  have logs : 2 * log (radius / (p : ℝ)) - log (radius / (p : ℝ)^2) = log radius := by
    rw [log_div positive.ne' pPositive.ne', log_div positive.ne' (pow_ne_zero 2 pPositive.ne'), log_pow]
    norm_num
    ring
  unfold centralUncutShiftLoss
  linarith only [first, second, firstError, secondError, logs]

/-- A uniform lower bound for the uncut physical Selberg denominator. The
finite Euler shifts are taken on the mod-30 harmonic sum and their signed
errors are absorbed before the one-sided squarefree counting charge. -/
theorem centralOrdinary_uncutNormalizer_strong {radius : ℝ} (radiusLower : 52200 ≤ radius) :
    0.2834108 * log radius + 0.3664 ≤ sprintChordSquareNormalizer radius radius := by
  have positive : 0 < radius := by linarith only [radiusLower]
  have logNonnegative : 0 ≤ log radius := log_nonneg (by linarith only [radiusLower])
  have valid (p : ℕ) (member : p ∈ centralUncutSelectedPrimes) : CentralUncutAdmissible p := by
    obtain ⟨prime, above, coprime, _⟩ := centralUncutSelectedPrimes_valid p member
    exact ⟨prime, above, coprime⟩
  have contained : centralUncutSelectedPrimes ⊆ centralUncutFullPrimes radius := by
    intro p member
    have bound : (p : ℝ) ≤ 199 := by exact_mod_cast (centralUncutSelectedPrimes_valid p member).2.2.2
    exact centralUncutFullPrimes_spec.mpr ⟨valid p member, bound.trans (by linarith only [radiusLower])⟩
  have first := centralUncut_firstOrder valid positive.le
  have extend := centralUncut_stage_subset contained (fun p member => (centralUncutFullPrimes_spec.mp member).1) positive.le
  have price := sum_le_sum (s := centralUncutSelectedPrimes) (fun p member =>
    mul_le_mul_of_nonneg_left (centralUncut_firstOrderPrice radiusLower (valid p member))
      (centralUncutCorrection_nonneg (valid p member)))
  have twoOver : (2 : ℝ) / radius ≤ 2 / 52200 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) radiusLower
  have base : (4 / 15 : ℝ) * log radius + 0.59254 - (2 / 52200 + 0.00018) ≤
      tailThirtyHarmonic radius := by
    linarith only [(abs_le.mp (centralOrdinary_uncutHarmonic_bounds positive)).1, twoOver]
  have card : ((sprintChordSquareSupport radius radius).card : ℝ) / radius ≤
      (4 / 15) * (1 - 1 / 49) + 2 / 52200 := by
    calc
      _ ≤ ((4 / 15) * (1 - 1 / 49) * radius + 2) / radius :=
        div_le_div_of_nonneg_right (centralUncut_card_le positive.le) positive.le
      _ = (4 / 15) * (1 - 1 / 49) + 2 / radius := by field_simp [positive.ne']
      _ ≤ _ := add_le_add le_rfl twoOver
  have slopeBound : (0.2834108 : ℝ) ≤
      (4 / 15) * (1 + ∑ p ∈ centralUncutSelectedPrimes, centralUncutCorrection p) := by
    have checked : (0.2834108 : ℚ) ≤
        (4 / 15) * (1 + ∑ p ∈ centralUncutSelectedPrimes, centralUncutCorrectionRat p) := by decide +kernel
    have real := (Rat.cast_le (K := ℝ)).mpr checked
    push_cast [Rat.cast_sum, centralUncut_correction_cast] at real
    norm_num at real ⊢
    exact real
  have shiftBound : (0.3664 : ℝ) ≤
      0.59254 - (2 / 52200 + 0.00018) +
        (∑ p ∈ centralUncutSelectedPrimes, centralUncutCorrection p * (0.59254 - centralUncutShiftLoss p)) -
        ((4 / 15) * (1 - 1 / 49) + 2 / 52200) := by
    have checked : (0.3664 : ℚ) ≤
        0.59254 - (2 / 52200 + 0.00018) +
          (∑ p ∈ centralUncutSelectedPrimes, centralUncutCorrectionRat p * (0.59254 - centralUncutShiftLossRat p)) -
          ((4 / 15) * (1 - 1 / 49) + 2 / 52200) := by decide +kernel
    have real := (Rat.cast_le (K := ℝ)).mpr checked
    push_cast [Rat.cast_sum, centralUncut_correction_cast, centralUncut_shiftLoss_cast] at real
    norm_num at real ⊢
    exact real
  have multiply := mul_le_mul_of_nonneg_right slopeBound logNonnegative
  have identity :
      ((4 / 15 : ℝ) * log radius + 0.59254 - (2 / 52200 + 0.00018)) +
        (∑ p ∈ centralUncutSelectedPrimes, centralUncutCorrection p *
          ((4 / 15) * log radius + 0.59254 - centralUncutShiftLoss p)) -
        ((4 / 15) * (1 - 1 / 49) + 2 / 52200) =
      ((4 / 15) * (1 + ∑ p ∈ centralUncutSelectedPrimes, centralUncutCorrection p)) * log radius +
        (0.59254 - (2 / 52200 + 0.00018) +
          (∑ p ∈ centralUncutSelectedPrimes, centralUncutCorrection p * (0.59254 - centralUncutShiftLoss p)) -
          ((4 / 15) * (1 - 1 / 49) + 2 / 52200)) := by
    have separate (p : ℕ) : centralUncutCorrection p * ((4 / 15) * log radius + 0.59254 - centralUncutShiftLoss p) =
        centralUncutCorrection p * ((4 / 15) * log radius) +
          centralUncutCorrection p * (0.59254 - centralUncutShiftLoss p) := by ring
    simp_rw [separate]
    rw [sum_add_distrib, ← sum_mul]
    ring
  rw [centralUncutNormalizer_eq]
  exact ((add_le_add multiply shiftBound).trans_eq identity.symm).trans
    (sub_le_sub (((add_le_add base price).trans first).trans extend) card)

theorem centralOrdinary_uncutNormalizer_le {radius : ℝ} (radiusLower : 52200 ≤ radius) :
    0.2824287 * log radius + 0.3652 ≤ sprintChordSquareNormalizer radius radius := by
  have logarithm : 0 ≤ log radius := log_nonneg (by linarith only [radiusLower])
  linarith only [centralOrdinary_uncutNormalizer_strong radiusLower, logarithm]

#print axioms centralOrdinary_uncutNormalizer_strong
#print axioms centralOrdinary_uncutNormalizer_le

end

end UnifiedSievePilot
