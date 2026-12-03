import SprintCentralAbelMertens
import OrdinaryDirectedExp
import ChenSections.Section4SpectralPowerIntegral

namespace UnifiedSievePilot

open Finset Real ChenSections ChenSections.MiddleRevised
open scoped Classical

noncomputable section

theorem sprintTailOrdinaryCutoffExp_large {logCutoff : ℝ} (large : (26.25 : ℝ) ≤ logCutoff) :
    (10^11 : ℝ) ≤ exp logCutoff := by
  have lower := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at lower
  have base := pow_le_pow_left₀ (show 0 ≤ (8 / 3 : ℝ) by norm_num) lower 26
  rw [← exp_nat_mul] at base
  calc
    (10^11 : ℝ) ≤ (8 / 3 : ℝ)^26 := by norm_num
    _ ≤ exp 26 := by simpa only [Nat.cast_ofNat, mul_one] using base
    _ ≤ exp logCutoff := exp_le_exp.mpr (by linarith only [large])

theorem sprintTailOrdinaryHarmonicError_le {logCutoff : ℝ} (large : (26.25 : ℝ) ≤ logCutoff) :
    0.13 * logCutoff * exp (-logCutoff / 2) ≤ 0.0000069 := by
  have tangent := add_one_le_exp ((logCutoff - 26.25) / 2)
  have ratio : logCutoff ≤ 26.25 * exp ((logCutoff - 26.25) / 2) := by
    linarith only [tangent, large]
  have moved := mul_le_mul_of_nonneg_right ratio (exp_pos (-logCutoff / 2)).le
  rw [mul_assoc, ← exp_add, show (logCutoff - 26.25) / 2 + -logCutoff / 2 = -13.125 by ring] at moved
  have directed := ordinaryRationalExp_sound (argument := 105 / 8) (scale := 16) (terms := 8)
    (by norm_num) (by norm_num) (by decide) (by decide)
  have rounding : (500000 : ℚ) ≤ (ordinaryRationalExp (105 / 8) 16 8).1 := by decide +kernel
  have expLower : (500000 : ℝ) ≤ exp 13.125 := by
    have value := ((Rat.cast_le (K := ℝ)).mpr rounding).trans directed.1
    norm_num at value ⊢
    exact value
  have bound : (0.13 : ℝ) * 26.25 * exp (-13.125) ≤ 0.0000069 := by
    rw [exp_neg, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) expLower).trans (by norm_num)
  linarith only [moved, bound]

theorem sprintTailOrdinaryCutoffPrefix_error [GeneralizedRiemannHypothesis] {logCutoff : ℝ}
    (large : 26.25 ≤ logCutoff) :
    |centralHarmonicPrefix (exp logCutoff) - log logCutoff - ChenSections.LowerRowProof.meisselMertensConstant| ≤
      0.0000069 :=
  (centralHarmonicPrefix_abs_defect_exp ((by norm_num : (10^9 : ℝ) ≤ 10^11).trans (sprintTailOrdinaryCutoffExp_large large))
    (by linarith only [large])).trans (sprintTailOrdinaryHarmonicError_le large)

/-- An arbitrary logarithmic tail interval above the actual sieve cutoff.
The replacement of 1/p by 1/(p−2) is included uniformly. -/
theorem sprintTailOrdinaryCutoffReciprocal_le [GeneralizedRiemannHypothesis] {left right : ℝ}
    (large : 26.25 ≤ left) (ordered : left ≤ right) :
    (∑ p ∈ (Ioc ⌊exp left⌋₊ ⌊exp right⌋₊).filter Nat.Prime, 1 / ((p : ℝ) - 2)) ≤
      (right - left) / left + 0.000015 := by
  let interval := (Ioc ⌊exp left⌋₊ ⌊exp right⌋₊).filter Nat.Prime
  have leftPos : 0 < left := by linarith only [large]
  have rightPos := leftPos.trans_le ordered
  have sumEq := centralHarmonicPrefix_add_mass (exp_le_exp.mpr ordered)
  change centralHarmonicPrefix (exp right) = centralHarmonicPrefix (exp left) +
    ∑ p ∈ interval, 1 / (p : ℝ) at sumEq
  have first := (abs_le.mp (sprintTailOrdinaryCutoffPrefix_error large)).1
  have last := (abs_le.mp (sprintTailOrdinaryCutoffPrefix_error (large.trans ordered))).2
  have logarithm : log right - log left ≤ (right - left) / left := by
    have tangent := log_le_sub_one_of_pos (div_pos rightPos leftPos)
    rw [log_div rightPos.ne' leftPos.ne', div_sub_one leftPos.ne'] at tangent
    exact tangent
  have plain : (∑ p ∈ interval, 1 / (p : ℝ)) ≤ (right - left) / left + 0.0000138 := by
    linarith only [sumEq, first, last, logarithm]
  have pLarge (p : ℕ) (member : p ∈ interval) : (10^11 : ℝ) ≤ p := by
    have h := (mem_Ioc.mp (mem_filter.mp member).1).1
    have above : exp left < (p : ℝ) := by
      by_contra! other
      exact (not_le_of_gt h) (Nat.le_floor other)
    exact (sprintTailOrdinaryCutoffExp_large large).trans above.le
  have difference (p : ℕ) (member : p ∈ interval) :
      1 / ((p : ℝ) - 2) ≤ 1 / (p : ℝ) + 4 * (1 / (p : ℝ)^2) := by
    have pPos : (0 : ℝ) < p := by linarith only [pLarge p member]
    have denom : 0 < (p : ℝ) - 2 := by linarith only [pLarge p member]
    have ratio : (p : ℝ) / ((p : ℝ) - 2) ≤ 2 := (div_le_iff₀ denom).mpr (by linarith only [pLarge p member])
    have exact : 1 / ((p : ℝ) - 2) - 1 / (p : ℝ) =
        (2 * ((p : ℝ) / ((p : ℝ) - 2))) * (1 / (p : ℝ)^2) := by
      field_simp [pPos.ne', denom.ne']; ring
    have bound := mul_le_mul_of_nonneg_right (show 2 * ((p : ℝ) / ((p : ℝ) - 2)) ≤ 4 by linarith only [ratio])
      (show 0 ≤ (1 : ℝ) / (p : ℝ)^2 by positivity)
    linarith only [exact, bound]
  have tail := ChenSections.Section4Spectrum.power_tail_at 2 (10^11 : ℝ) (by norm_num) (by norm_num)
    interval pLarge
  have conv (x : ℝ) (nonnegative : 0 ≤ x) : x ^ (- (2 : ℝ)) = 1 / x ^ (2 : ℕ) := by
    rw [rpow_neg nonnegative, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, one_div]
  have square : (∑ p ∈ interval, 1 / (p : ℝ)^2) ≤ 0.00000000002 := by
    refine (le_of_eq ?_).trans (tail.trans ?_)
    · exact sum_congr rfl (fun p _ => (conv (p : ℝ) (Nat.cast_nonneg p)).symm)
    · norm_num [Real.rpow_neg, Real.rpow_natCast]
  have sumBound := sum_le_sum difference
  rw [sum_add_distrib, ← mul_sum] at sumBound
  linarith only [plain, square, sumBound]

#print axioms sprintTailOrdinaryCutoffReciprocal_le

end

end UnifiedSievePilot
