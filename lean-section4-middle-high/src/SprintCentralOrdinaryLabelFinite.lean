import SprintCentralOrdinaryLabelProduct

namespace UnifiedSievePilot

open Real

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem centralLabelFiniteBlock1 {prime : ℕ} (inside : prime ∈ Set.Icc 13 313) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.7424 := by
  have verified : centralVolumeUpperGrid_check (0.7424 : ℚ) 313 13
      [14, 17, 21, 25, 30, 34, 38, 42, 47, 56, 61, 70, 75, 85, 95,
       101, 111, 127, 138, 149, 160, 171, 182, 199, 223, 234, 252, 270, 288, 313] = true := by decide +kernel
  exact (centralVolumeUpperGrid_sound verified inside).trans_eq (by norm_num)

private theorem centralLabelFiniteBlock2 {prime : ℕ} (inside : prime ∈ Set.Icc 314 1212) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.7424 := by
  have verified : centralVolumeUpperGrid_check (0.7424 : ℚ) 1212 314
      [337, 356, 375, 394, 413, 432, 451, 477, 503, 536, 556, 569, 589, 609, 636,
       663, 704, 739, 774, 816, 844, 879, 915, 950, 986, 1022, 1065, 1116, 1168, 1212] = true := by decide +kernel
  exact (centralVolumeUpperGrid_sound verified inside).trans_eq (by norm_num)

private theorem centralLabelFiniteBlock3 {prime : ℕ} (inside : prime ∈ Set.Icc 1213 3174) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.7424 := by
  have verified : centralVolumeUpperGrid_check (0.7424 : ℚ) 3174 1213
      [1249, 1301, 1361, 1407, 1437, 1474, 1519, 1572, 1633, 1711, 1781, 1843, 1898, 1961, 2015,
       2078, 2133, 2205, 2261, 2316, 2388, 2469, 2558, 2639, 2695, 2777, 2875, 2975, 3082, 3174] = true := by decide +kernel
  exact (centralVolumeUpperGrid_sound verified inside).trans_eq (by norm_num)

private theorem centralLabelFiniteBlock4 {prime : ℕ} (inside : prime ∈ Set.Icc 3175 6825) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.7424 := by
  have verified : centralVolumeUpperGrid_check (0.7424 : ℚ) 6825 3175
      [3248, 3315, 3389, 3481, 3565, 3666, 3767, 3878, 3988, 4091, 4211, 4323, 4444, 4557, 4678,
       4808, 4939, 5052, 5193, 5325, 5448, 5580, 5721, 5872, 6051, 6194, 6328, 6499, 6671, 6825] = true := by decide +kernel
  exact (centralVolumeUpperGrid_sound verified inside).trans_eq (by norm_num)

private theorem centralLabelFiniteBlock5 {prime : ℕ} (inside : prime ∈ Set.Icc 6826 13541) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.7424 := by
  have verified : centralVolumeUpperGrid_check (0.7424 : ℚ) 13541 6826
      [6988, 7179, 7352, 7535, 7690, 7883, 8085, 8251, 8436, 8621, 8778, 8973, 9188, 9403, 9628,
       9863, 10137, 10383, 10659, 10926, 11183, 11451, 11699, 11919, 12140, 12380, 12630, 12920, 13220, 13541] = true := by decide +kernel
  exact (centralVolumeUpperGrid_sound verified inside).trans_eq (by norm_num)

private theorem centralLabelFiniteBlock6 {prime : ℕ} (inside : prime ∈ Set.Icc 13542 25001) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.7424 := by
  have verified : centralVolumeUpperGrid_check (0.7424 : ℚ) 25001 13542
      [13843, 14166, 14469, 14753, 15066, 15371, 15726, 16083, 16480, 16859, 17207, 17586, 17986, 18387, 18830,
       19233, 19585, 19999, 20403, 20839, 21235, 21672, 22131, 22633, 23104, 23649, 24175, 24785, 25001] = true := by decide +kernel
  exact (centralVolumeUpperGrid_sound verified inside).trans_eq (by norm_num)

/-- The directed upper product bound covers every possible predecessor
of a retained tested Rosser prime at the initial central lengths. -/
theorem centralOrdinaryLabel_finite {prime : ℕ} (lower : 13 ≤ prime) (upper : prime ≤ 25001) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.7424 := by
  by_cases inBlock1 : prime ≤ 313
  · exact centralLabelFiniteBlock1 ⟨by omega, inBlock1⟩
  by_cases inBlock2 : prime ≤ 1212
  · exact centralLabelFiniteBlock2 ⟨by omega, inBlock2⟩
  by_cases inBlock3 : prime ≤ 3174
  · exact centralLabelFiniteBlock3 ⟨by omega, inBlock3⟩
  by_cases inBlock4 : prime ≤ 6825
  · exact centralLabelFiniteBlock4 ⟨by omega, inBlock4⟩
  by_cases inBlock5 : prime ≤ 13541
  · exact centralLabelFiniteBlock5 ⟨by omega, inBlock5⟩
  exact centralLabelFiniteBlock6 ⟨by omega, upper⟩

#print axioms centralOrdinaryLabel_finite

end UnifiedSievePilot
