import OrdinaryDirectedLog
import OrdinaryPrunedRosserProjection
import RowAssembly

namespace UnifiedSievePilot

open Real

noncomputable section

/-- High-mark principal price, including both pieces of the ordinary ramp. -/
def sprintTailHighMarkPrincipal : ℝ :=
  (1.78108 * (3 / 32) / 0.4838) *
    (log ((31 / 96) * (0.4838 - 21 / 80) / ((21 / 80) * (0.4838 - 31 / 96))) +
      ((65 / 192) * log ((65 / 192) / (31 / 96)) +
        (65 / 192 - 0.4838) * log ((0.4838 - 31 / 96) / (0.4838 - 65 / 192))) /
        (65 / 192 - 31 / 96))

theorem sprintTailHighMarkPrincipal_le : sprintTailHighMarkPrincipal ≤ 0.207083917195 := by
  have first := (ordinaryRationalLogStep_sound (numerator := 343015) (denominator := 202713)
    (by decide) (by decide) 16).2.trans (Rat.cast_le.mpr
      (show (ordinaryRationalLogStep 343015 202713 16).2 ≤ 0.52598299239826 by decide +kernel))
  have second := (ordinaryRationalLogStep_sound (numerator := 65) (denominator := 62)
    (by decide) (by decide) 16).2.trans (Rat.cast_le.mpr
      (show (ordinaryRationalLogStep 65 62 16).2 ≤ 0.04725288485055 by decide +kernel))
  have third := (Rat.cast_le.mpr
      (show 0.10216569819369 ≤ (ordinaryRationalLogStep 19306 17431 16).1 by decide +kernel)).trans
    (ordinaryRationalLogStep_sound (numerator := 19306) (denominator := 17431)
      (by decide) (by decide) 16).1
  norm_num at first second third
  unfold sprintTailHighMarkPrincipal
  norm_num [div_eq_mul_inv] at first second third ⊢
  linarith only [first, second, third]

private def sprintTailOrdinaryAbelDensity (length : ℝ) : ℝ :=
  0.12 * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2)

/-- Abel correction for the low marked-prime window. -/
def sprintTailOrdinaryLowAbel (length : ℝ) : ℝ :=
  (1.78108 * (3 / 32) / (0.475 - 21 / 80)) *
    (0.000222 + sprintTailOrdinaryAbelDensity length + (exp ((3 / 32) * length) - 1)⁻¹)

/-- Abel correction for the high marked-prime window. -/
def sprintTailOrdinaryHighAbel (length : ℝ) : ℝ :=
  (1.78108 * (3 / 32) / (0.4838 - 65 / 192)) *
    (2 * sprintTailOrdinaryAbelDensity length + (exp ((21 / 80) * length) - 1)⁻¹)

def sprintTailOrdinaryAbel (length : ℝ) : ℝ :=
  sprintTailOrdinaryLowAbel length + sprintTailOrdinaryHighAbel length

private theorem sprintTail_twoMillion_le_exp {x : ℝ} (anchor : 16 ≤ x) :
    (2000000 : ℝ) ≤ exp x := by
  have expOne : (5 / 2 : ℝ) ≤ exp 1 := by
    have series := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at series ⊢
    exact_mod_cast series
  calc
    _ ≤ (5 / 2 : ℝ)^16 := by norm_num
    _ ≤ (exp 1)^16 := pow_le_pow_left₀ (by norm_num) expOne 16
    _ = exp 16 := by rw [← exp_nat_mul]; norm_num
    _ ≤ _ := exp_le_exp.mpr anchor

private theorem sprintTail_inverseGate_le {x : ℝ} (anchor : 16 ≤ x) :
    (exp x - 1)⁻¹ ≤ (0.000001 : ℝ) := by
  have exponential := sprintTail_twoMillion_le_exp anchor
  rw [inv_eq_one_div]
  apply (div_le_iff₀ (by linarith only [exponential])).mpr
  linarith only [exponential]

theorem sprintTailAbel_add_restoration_le {length : ℝ} (lengthLower : 280 ≤ length) :
    sprintTailOrdinaryAbel length + 0.306 * exp (-(3 / 32) * length) ≤ 0.000181 := by
  have density : 0.12 * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2) ≤ 0.000001 := by
    let argument : ℝ := ((21 / 80) * length) / 4
    have linear : argument ≤ exp argument := by linarith only [add_one_le_exp argument]
    have exponential := sprintTail_twoMillion_le_exp (x := argument) (by
      dsimp [argument]
      linarith only [lengthLower])
    have densityRatio : (0.48 : ℝ) / exp argument ≤ 0.000001 :=
      (div_le_iff₀ (exp_pos _)).mpr (by linarith only [exponential])
    calc
      _ = (0.48 * argument) * exp (-argument * 2) := by dsimp [argument]; ring_nf
      _ ≤ (0.48 * exp argument) * exp (-argument * 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left linear (by norm_num)) (exp_pos _).le
      _ = 0.48 / exp argument := by
        rw [mul_assoc, ← exp_add, show argument + -argument * 2 = -argument by ring, exp_neg, div_eq_mul_inv]
      _ ≤ _ := densityRatio
  have lowGate := sprintTail_inverseGate_le (x := (3 / 32) * length) (by linarith only [lengthLower])
  have highGate := sprintTail_inverseGate_le (x := (21 / 80) * length) (by linarith only [lengthLower])
  have restoration : 0.306 * exp (-(3 / 32) * length) ≤ 0.000001 := by
    have exponential := sprintTail_twoMillion_le_exp (x := (3 / 32) * length) (by linarith only [lengthLower])
    rw [show -(3 / 32 : ℝ) * length = -((3 / 32) * length) by ring, exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (exp_pos _)).mpr (by linarith only [exponential])
  unfold sprintTailOrdinaryAbel sprintTailOrdinaryLowAbel sprintTailOrdinaryHighAbel
    sprintTailOrdinaryAbelDensity
  norm_num [div_eq_mul_inv] at density lowGate highGate restoration ⊢
  linarith only [density, lowGate, highGate, restoration]

/-- The exact low-mark net of the physical averaged Rosser progressions. -/
def sprintTailOrdinaryLowNet (N : ℕ) (bases coordinates : Finset ℕ) : ℝ :=
  ordinaryPrunedRosserProgressionForm N 1 bases coordinates .lower (ordinaryUnmarkedLevel (log (N : ℝ))) -
    ordinaryPrunedLowRosserPayment N bases coordinates

/-- Terms discarded when restoring the pruned Mangoldt score to the actual score. -/
def sprintTailOrdinaryRestoration (N : ℕ) (bases : Finset ℕ) : ℝ :=
  (((N.sqrt : ℝ) + 1) * (log (N : ℝ) / 4) + 6 * ((bases.card : ℝ) * (log (N : ℝ) / 4))) +
    actualOrdinarySquareDeduction N

/-- The supplement's ordinary base before distribution. The hypotheses are
the precise physical low net, high marked, and terminal inequalities. -/
theorem sprintTailOrdinaryBase_of_physical_components {N : ℕ} (bases coordinates : Finset ℕ)
    (lengthLower : 280 ≤ log (N : ℝ)) (primeBases : ∀ p ∈ bases, Nat.Prime p)
    {distributionError restorationPrice : ℝ}
    (lowNet : (0.4065696748 - distributionError - sprintTailOrdinaryLowAbel (log (N : ℝ))) * sieveScale N ≤
      sprintTailOrdinaryLowNet N bases coordinates)
    (highMarks : ordinaryPrunedHighMarkPayment N bases ≤
      (sprintTailHighMarkPrincipal + sprintTailOrdinaryHighAbel (log (N : ℝ))) * sieveScale N)
    (restoration : sprintTailOrdinaryRestoration N bases ≤
      restorationPrice * sieveScale N)
    (abelAndRestoration : sprintTailOrdinaryAbel (log (N : ℝ)) + restorationPrice ≤ 0.000225512205) :
    (0.1992602454 - distributionError) * sieveScale N ≤ actualOrdinaryScore N := by
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [lengthLower]
  have NPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthPositive)
  have headBelow : (7 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)) := by
    have large := sprintTail_twoMillion_le_exp (x := (3 / 32) * log (N : ℝ)) (by linarith only [lengthLower])
    linarith only [large]
  have physical := ordinaryPrunedMangoldtScore_ge_rosserComponents lengthPositive headBelow bases coordinates
  change sprintTailOrdinaryLowNet N bases coordinates - ordinaryPrunedHighMarkPayment N bases ≤
    ordinaryPrunedMangoldtScore N bases at physical
  have final := actualOrdinaryScore_ge_prunedMangoldt lengthPositive bases primeBases
  have scalar : 0.1992602454 - distributionError ≤
      0.4065696748 - distributionError - sprintTailOrdinaryLowAbel (log (N : ℝ)) -
      (sprintTailHighMarkPrincipal + sprintTailOrdinaryHighAbel (log (N : ℝ))) - restorationPrice := by
    unfold sprintTailOrdinaryAbel at abelAndRestoration
    linarith only [sprintTailHighMarkPrincipal_le, abelAndRestoration]
  have scaled := mul_le_mul_of_nonneg_right scalar (sieveScale_pos NPositive).le
  unfold sprintTailOrdinaryRestoration at restoration
  simp only [sub_mul] at scaled
  linarith only [scaled, lowNet, highMarks, restoration, physical, final]

#print axioms sprintTailHighMarkPrincipal_le
#print axioms sprintTailAbel_add_restoration_le
#print axioms sprintTailOrdinaryBase_of_physical_components

end

end UnifiedSievePilot
