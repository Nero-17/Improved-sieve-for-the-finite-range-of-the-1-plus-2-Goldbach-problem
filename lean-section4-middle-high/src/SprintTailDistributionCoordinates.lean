import OrdinaryDirectedLog
import SprintTailDistributionEndpoint

namespace UnifiedSievePilot

open scoped BigOperators

/-- Exact reciprocal prefix in the last-prime distribution cost. -/
def tailLastPrimeReciprocalPrefix (lastPrime : ℕ) : ℚ :=
  ∑ p ∈ Finset.range (lastPrime + 1), if p.Prime then 1 / (p : ℚ) else 0

noncomputable def tailHarmonicAnchor : ℝ :=
  Real.log (105 / 4) + 0.261498 + (16 / 81) * Real.exp (-(81 / 16))

noncomputable def tailHarmonicAt280 (lastPrime : ℕ) : ℝ :=
  tailHarmonicAnchor - (tailLastPrimeReciprocalPrefix lastPrime : ℝ)

private theorem tailRat_le_real {a b : ℚ} (ordered : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := by
  exact_mod_cast ordered

private theorem tailHarmonicAnchor_bounds : tailHarmonicAnchor ∈ Set.Icc 3.53040 3.53043 := by
  have log105 := ordinaryRationalLog_sound (input := 105) (scale := 6) (by decide) 12
  have log4 := ordinaryRationalLog_sound (input := 4) (scale := 2) (by decide) 12
  have log105Lower : (4.65396034 : ℝ) ≤ Real.log 105 := by
    refine le_trans ?_ log105.1
    convert tailRat_le_real (show (4.65396034 : ℚ) ≤ (ordinaryRationalLog 105 6 12).1 from by decide +kernel) using 1 <;> norm_num
  have log105Upper : Real.log 105 ≤ (4.65396036 : ℝ) := by
    refine log105.2.trans ?_
    convert tailRat_le_real (show (ordinaryRationalLog 105 6 12).2 ≤ (4.65396036 : ℚ) from by decide +kernel) using 1 <;> norm_num
  have log4Lower : (1.38629435 : ℝ) ≤ Real.log 4 := by
    refine le_trans ?_ log4.1
    convert tailRat_le_real (show (1.38629435 : ℚ) ≤ (ordinaryRationalLog 4 2 12).1 from by decide +kernel) using 1 <;> norm_num
  have log4Upper : Real.log 4 ≤ (1.38629437 : ℝ) := by
    refine log4.2.trans ?_
    convert tailRat_le_real (show (ordinaryRationalLog 4 2 12).2 ≤ (1.38629437 : ℚ) from by decide +kernel) using 1 <;> norm_num
  have expCertificate := ordinaryRationalExp_sound (argument := (81 / 16 : ℚ))
    (scale := 6) (terms := 12) (by norm_num) (by norm_num) (by decide) (by decide)
  have expLower : (157.9 : ℝ) ≤ Real.exp (81 / 16) := by
    have lower : (157.9 : ℝ) ≤ ((ordinaryRationalExp (81 / 16) 6 12).1 : ℝ) := by
      convert tailRat_le_real (show (157.9 : ℚ) ≤ (ordinaryRationalExp (81 / 16) 6 12).1 from by decide +kernel) using 1 <;> norm_num
    convert lower.trans expCertificate.1 using 1 <;> norm_num
  have expUpper : Real.exp (81 / 16) ≤ (158.1 : ℝ) := by
    have upper : ((ordinaryRationalExp (81 / 16) 6 12).2 : ℝ) ≤ (158.1 : ℝ) := by
      convert tailRat_le_real (show (ordinaryRationalExp (81 / 16) 6 12).2 ≤ (158.1 : ℚ) from by decide +kernel) using 1 <;> norm_num
    convert expCertificate.2.trans upper using 1 <;> norm_num
  have inverseLower := one_div_le_one_div_of_le (Real.exp_pos (81 / 16)) expUpper
  have inverseUpper := one_div_le_one_div_of_le (show (0 : ℝ) < 157.9 by norm_num) expLower
  have epsilonLower := mul_le_mul_of_nonneg_left inverseLower (show (0 : ℝ) ≤ 16 / 81 by norm_num)
  have epsilonUpper := mul_le_mul_of_nonneg_left inverseUpper (show (0 : ℝ) ≤ 16 / 81 by norm_num)
  unfold tailHarmonicAnchor
  rw [Real.log_div (by norm_num) (by norm_num), Real.exp_neg, ← one_div]
  exact ⟨by linarith only [log105Lower, log4Upper, epsilonLower],
    by linarith only [log105Upper, log4Lower, epsilonUpper]⟩

private theorem tailHarmonicAt280_of_prefix {lastPrime : ℕ} (lower upper : ℚ)
    (prefixUpper : tailLastPrimeReciprocalPrefix lastPrime ≤ 3.53040 - lower)
    (prefixLower : 3.53043 - upper ≤ tailLastPrimeReciprocalPrefix lastPrime) :
    tailHarmonicAt280 lastPrime ∈ Set.Icc (lower : ℝ) (upper : ℝ) := by
  have upperReal : (tailLastPrimeReciprocalPrefix lastPrime : ℝ) ≤
      ((3.53040 - lower : ℚ) : ℝ) := by exact_mod_cast prefixUpper
  have lowerReal : ((3.53043 - upper : ℚ) : ℝ) ≤
      (tailLastPrimeReciprocalPrefix lastPrime : ℝ) := by exact_mod_cast prefixLower
  push_cast at upperReal lowerReal
  norm_num at upperReal lowerReal
  unfold tailHarmonicAt280
  exact ⟨by linarith only [tailHarmonicAnchor_bounds.1, upperReal],
    by linarith only [tailHarmonicAnchor_bounds.2, lowerReal]⟩

/-- Directed logarithm and exact reciprocal certificates for the six physical
last-prime endpoints of the late estimate. -/
theorem tailHarmonicAt280_boxes :
    tailHarmonicAt280 11 ∈ Set.Icc 2.263 2.264 ∧
    tailHarmonicAt280 29 ∈ Set.Icc 1.996 1.997 ∧
    tailHarmonicAt280 31 ∈ Set.Icc 1.964 1.965 ∧
    tailHarmonicAt280 53 ∈ Set.Icc 1.849 1.850 ∧
    tailHarmonicAt280 59 ∈ Set.Icc 1.832 1.833 ∧
    tailHarmonicAt280 251 ∈ Set.Icc 1.546 1.547 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tailHarmonicAt280_of_prefix (lastPrime := 11) 2.263 2.264 (by decide +kernel) (by decide +kernel)
  · exact tailHarmonicAt280_of_prefix (lastPrime := 29) 1.996 1.997 (by decide +kernel) (by decide +kernel)
  · exact tailHarmonicAt280_of_prefix (lastPrime := 31) 1.964 1.965 (by decide +kernel) (by decide +kernel)
  · exact tailHarmonicAt280_of_prefix (lastPrime := 53) 1.849 1.850 (by decide +kernel) (by decide +kernel)
  · exact tailHarmonicAt280_of_prefix (lastPrime := 59) 1.832 1.833 (by decide +kernel) (by decide +kernel)
  · exact tailHarmonicAt280_of_prefix (lastPrime := 251) 1.546 1.547 (by decide +kernel) (by decide +kernel)

end UnifiedSievePilot

#print axioms UnifiedSievePilot.tailHarmonicAt280_boxes
