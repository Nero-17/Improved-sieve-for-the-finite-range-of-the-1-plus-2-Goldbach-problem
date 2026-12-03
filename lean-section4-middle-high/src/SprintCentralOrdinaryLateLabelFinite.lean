import SprintCentralOrdinaryLabelProduct

namespace UnifiedSievePilot

open Real

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem centralLateLabelFiniteBlock1 {prime : ℕ} (inside : prime ∈ Set.Icc 13 262) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.74138 := by
  have verified : centralVolumeUpperGrid_check (0.74138 : ℚ) 262 13
      [13, 17, 21, 25, 30, 34, 38, 42, 47, 56,
       61, 70, 75, 85, 95, 100, 105, 115, 132, 143,
       153, 164, 175, 187, 198, 215, 227, 238, 250, 262] = true := by decide +kernel
  exact (centralVolumeUpperGrid_sound verified inside).trans_eq (by norm_num)

private theorem centralLateLabelFiniteBlock2 {prime : ℕ} (inside : prime ∈ Set.Icc 263 864) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.74138 := by
  have verified : centralVolumeUpperGrid_check (0.74138 : ℚ) 864 263
      [274, 292, 310, 322, 341, 353, 372, 384, 403, 422,
       441, 460, 479, 505, 532, 552, 565, 578, 597, 610,
       630, 651, 678, 712, 739, 767, 795, 815, 836, 864] = true := by decide +kernel
  exact (centralVolumeUpperGrid_sound verified inside).trans_eq (by norm_num)

private theorem centralLateLabelFiniteBlock3 {prime : ℕ} (inside : prime ∈ Set.Icc 865 1932) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.74138 := by
  have verified : centralVolumeUpperGrid_check (0.74138 : ℚ) 1932 865
      [899, 927, 949, 977, 1005, 1026, 1055, 1091, 1127, 1171,
       1208, 1237, 1281, 1311, 1363, 1393, 1415, 1430, 1452, 1481,
       1511, 1557, 1594, 1632, 1693, 1740, 1786, 1832, 1879, 1932] = true := by decide +kernel
  exact (centralVolumeUpperGrid_sound verified inside).trans_eq (by norm_num)

private theorem centralLateLabelFiniteBlock4 {prime : ℕ} (inside : prime ∈ Set.Icc 1933 3294) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.74138 := by
  have verified : centralVolumeUpperGrid_check (0.74138 : ℚ) 3294 1933
      [1971, 1995, 2025, 2064, 2103, 2150, 2205, 2237, 2268, 2300,
       2347, 2395, 2458, 2514, 2555, 2602, 2634, 2666, 2698, 2746,
       2811, 2885, 2950, 3008, 3065, 3122, 3180, 3212, 3253, 3294] = true := by decide +kernel
  exact (centralVolumeUpperGrid_sound verified inside).trans_eq (by norm_num)

private theorem centralLateLabelFiniteBlock5 {prime : ℕ} (inside : prime ∈ Set.Icc 3295 5141) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.74138 := by
  have verified : centralVolumeUpperGrid_check (0.74138 : ℚ) 5141 3295
      [3319, 3360, 3409, 3459, 3492, 3533, 3583, 3650, 3717, 3784,
       3851, 3918, 3985, 4045, 4112, 4189, 4257, 4333, 4402, 4470,
       4538, 4607, 4675, 4753, 4821, 4899, 4942, 4993, 5063, 5141] = true := by decide +kernel
  exact (centralVolumeUpperGrid_sound verified inside).trans_eq (by norm_num)

private theorem centralLateLabelFiniteBlock6 {prime : ℕ} (inside : prime ∈ Set.Icc 5142 7461) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.74138 := by
  have verified : centralVolumeUpperGrid_check (0.74138 : ℚ) 7461 5142
      [5210, 5280, 5340, 5392, 5427, 5479, 5549, 5619, 5671, 5750,
       5838, 5908, 6014, 6085, 6155, 6235, 6315, 6403, 6519, 6591,
       6680, 6760, 6832, 6921, 7020, 7137, 7236, 7326, 7407, 7461] = true := by decide +kernel
  exact (centralVolumeUpperGrid_sound verified inside).trans_eq (by norm_num)

private theorem centralLateLabelFiniteBlock7 {prime : ℕ} (inside : prime ∈ Set.Icc 7462 10094) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.74138 := by
  have verified : centralVolumeUpperGrid_check (0.74138 : ℚ) 10094 7462
      [7515, 7569, 7650, 7750, 7850, 7931, 8022, 8104, 8186, 8259,
       8332, 8423, 8496, 8551, 8615, 8669, 8733, 8816, 8898, 9000,
       9082, 9175, 9267, 9359, 9461, 9581, 9693, 9814, 9944, 10094] = true := by decide +kernel
  exact (centralVolumeUpperGrid_sound verified inside).trans_eq (by norm_num)

private theorem centralLateLabelFiniteBlock8 {prime : ℕ} (inside : prime ∈ Set.Icc 10095 13250) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.74138 := by
  have verified : centralVolumeUpperGrid_check (0.74138 : ℚ) 13250 10095
      [10215, 10346, 10505, 10646, 10768, 10891, 11022, 11126, 11239, 11333,
       11446, 11540, 11635, 11720, 11795, 11852, 11927, 12003, 12088, 12164,
       12268, 12353, 12439, 12534, 12638, 12762, 12887, 12982, 13116, 13250] = true := by decide +kernel
  exact (centralVolumeUpperGrid_sound verified inside).trans_eq (by norm_num)

private theorem centralLateLabelFiniteBlock9 {prime : ℕ} (inside : prime ∈ Set.Icc 13251 17096) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.74138 := by
  have verified : centralVolumeUpperGrid_check (0.74138 : ℚ) 17096 13251
      [13394, 13510, 13634, 13750, 13875, 14000, 14135, 14241, 14328, 14415,
       14492, 14579, 14675, 14772, 14897, 15043, 15150, 15276, 15402, 15568,
       15714, 15870, 16037, 16203, 16380, 16537, 16684, 16831, 16968, 17096] = true := by decide +kernel
  exact (centralVolumeUpperGrid_sound verified inside).trans_eq (by norm_num)

private theorem centralLateLabelFiniteBlock10 {prime : ℕ} (inside : prime ∈ Set.Icc 17097 20986) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.74138 := by
  have verified : centralVolumeUpperGrid_check (0.74138 : ℚ) 20986 17097
      [17234, 17371, 17489, 17647, 17795, 17943, 18091, 18250, 18418, 18607,
       18796, 18954, 19064, 19153, 19232, 19321, 19410, 19480, 19609, 19758,
       19868, 19987, 20097, 20216, 20356, 20496, 20636, 20756, 20886, 20986] = true := by decide +kernel
  exact (centralVolumeUpperGrid_sound verified inside).trans_eq (by norm_num)

private theorem centralLateLabelFiniteBlock11 {prime : ℕ} (inside : prime ∈ Set.Icc 20987 26210) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.74138 := by
  have verified : centralVolumeUpperGrid_check (0.74138 : ℚ) 26210 20987
      [21106, 21227, 21377, 21488, 21598, 21749, 21900, 22071, 22242, 22414,
       22596, 22757, 22950, 23122, 23335, 23548, 23700, 23903, 24127, 24402,
       24627, 24831, 25005, 25178, 25352, 25525, 25678, 25852, 26026, 26210] = true := by decide +kernel
  exact (centralVolumeUpperGrid_sound verified inside).trans_eq (by norm_num)

private theorem centralLateLabelFiniteBlock12 {prime : ℕ} (inside : prime ∈ Set.Icc 26211 31449) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.74138 := by
  have verified : centralVolumeUpperGrid_check (0.74138 : ℚ) 31449 26211
      [26395, 26579, 26754, 26959, 27186, 27381, 27546, 27710, 27844, 28029,
       28215, 28391, 28525, 28669, 28896, 29114, 29300, 29507, 29725, 29922,
       30099, 30244, 30410, 30566, 30721, 30867, 31012, 31137, 31262, 31449] = true := by decide +kernel
  exact (centralVolumeUpperGrid_sound verified inside).trans_eq (by norm_num)

private theorem centralLateLabelFiniteBlock13 {prime : ℕ} (inside : prime ∈ Set.Icc 31450 31622) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.74138 := by
  have verified : centralVolumeUpperGrid_check (0.74138 : ℚ) 31622 31450
      [31605, 31622] = true := by decide +kernel
  exact (centralVolumeUpperGrid_sound verified inside).trans_eq (by norm_num)

/-- The stricter central upper product reaches the analytic threshold. -/
theorem centralOrdinaryLateLabel_finite {prime : ℕ} (lower : 13 ≤ prime) (upper : prime ≤ 31622) :
    ordinaryPrimeVolumeBefore (prime : ℝ) * log (prime : ℝ) ≤ 0.74138 := by
  by_cases inBlock1 : prime ≤ 262
  · exact centralLateLabelFiniteBlock1 ⟨by omega, inBlock1⟩
  by_cases inBlock2 : prime ≤ 864
  · exact centralLateLabelFiniteBlock2 ⟨by omega, inBlock2⟩
  by_cases inBlock3 : prime ≤ 1932
  · exact centralLateLabelFiniteBlock3 ⟨by omega, inBlock3⟩
  by_cases inBlock4 : prime ≤ 3294
  · exact centralLateLabelFiniteBlock4 ⟨by omega, inBlock4⟩
  by_cases inBlock5 : prime ≤ 5141
  · exact centralLateLabelFiniteBlock5 ⟨by omega, inBlock5⟩
  by_cases inBlock6 : prime ≤ 7461
  · exact centralLateLabelFiniteBlock6 ⟨by omega, inBlock6⟩
  by_cases inBlock7 : prime ≤ 10094
  · exact centralLateLabelFiniteBlock7 ⟨by omega, inBlock7⟩
  by_cases inBlock8 : prime ≤ 13250
  · exact centralLateLabelFiniteBlock8 ⟨by omega, inBlock8⟩
  by_cases inBlock9 : prime ≤ 17096
  · exact centralLateLabelFiniteBlock9 ⟨by omega, inBlock9⟩
  by_cases inBlock10 : prime ≤ 20986
  · exact centralLateLabelFiniteBlock10 ⟨by omega, inBlock10⟩
  by_cases inBlock11 : prime ≤ 26210
  · exact centralLateLabelFiniteBlock11 ⟨by omega, inBlock11⟩
  by_cases inBlock12 : prime ≤ 31449
  · exact centralLateLabelFiniteBlock12 ⟨by omega, inBlock12⟩
  exact centralLateLabelFiniteBlock13 ⟨by omega, upper⟩

#print axioms centralOrdinaryLateLabel_finite

end UnifiedSievePilot
