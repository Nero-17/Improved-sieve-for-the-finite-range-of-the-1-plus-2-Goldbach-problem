import OrdinaryDirectedLog
import SprintTailOrdinaryVolumeSharp
import SprintTailBaseLabels
import RSBounds.PsiFinite.BaseCert

namespace UnifiedSievePilot

open Finset Real ChenSections UpperProduct
open scoped BigOperators

private def tailLabelTicksScale : ℕ := 1000000000000

private def tailLabelNextTicks (ticks p : ℕ) : ℕ :=
  ⌈(ticks : ℚ) * (1 - 1 / ((p : ℚ) - 1))⌉₊

private def tailLabelSmallCheck : ℕ → List ℕ → Bool
  | _, [] => true
  | ticks, p :: rest =>
      (if p < 13 then true else
        decide (2 ^ p.log2 ≤ p ∧ ((ticks : ℚ) / tailLabelTicksScale) *
          (ordinaryRationalLog p p.log2 8).2 ≤ 0.741)) &&
      tailLabelSmallCheck (tailLabelNextTicks ticks p) rest

private def tailFiniteLabelPrimes : List ℕ :=
  PsiFinite.basePrimes.filter fun p => Nat.blt p 4559

private theorem tailLabelSmallCheck_append (left right : List ℕ) (ticks : ℕ) :
    tailLabelSmallCheck ticks (left ++ right) =
      (tailLabelSmallCheck ticks left &&
        tailLabelSmallCheck (left.foldl tailLabelNextTicks ticks) right) := by
  induction left generalizing ticks with
  | nil => simp [tailLabelSmallCheck]
  | cons p rest ih =>
    simp [tailLabelSmallCheck, ih, Bool.and_assoc]

private theorem tailLabelCheck_join {left right : List ℕ} {ticks seam : ℕ}
    (leftCheck : tailLabelSmallCheck ticks left = true)
    (seamCheck : left.foldl tailLabelNextTicks ticks = seam)
    (rightCheck : tailLabelSmallCheck seam right = true) :
    tailLabelSmallCheck ticks (left ++ right) = true := by
  rw [tailLabelSmallCheck_append, leftCheck, seamCheck, rightCheck]
  decide

private def tailLabelChunk0 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
private theorem tailLabelChunk0_verified :
    tailLabelSmallCheck 1000000000000 tailLabelChunk0 = true ∧
    tailLabelChunk0.foldl tailLabelNextTicks 1000000000000 = 159150197600 := by
  decide +kernel
private def tailLabelChunk1 : List ℕ := [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227]
private theorem tailLabelChunk1_verified :
    tailLabelSmallCheck 159150197600 tailLabelChunk1 = true ∧
    tailLabelChunk1.foldl tailLabelNextTicks 159150197600 = 135406759408 := by
  decide +kernel
private def tailLabelChunk2 : List ℕ := [229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367]
private theorem tailLabelChunk2_verified :
    tailLabelSmallCheck 135406759408 tailLabelChunk2 = true ∧
    tailLabelChunk2.foldl tailLabelNextTicks 135406759408 = 124554919260 := by
  decide +kernel
private def tailLabelChunk3 : List ℕ := [373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]
private theorem tailLabelChunk3_verified :
    tailLabelSmallCheck 124554919260 tailLabelChunk3 = true ∧
    tailLabelChunk3.foldl tailLabelNextTicks 124554919260 = 117878001713 := by
  decide +kernel
private def tailLabelChunk4 : List ℕ := [521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661]
private theorem tailLabelChunk4_verified :
    tailLabelSmallCheck 117878001713 tailLabelChunk4 = true ∧
    tailLabelChunk4.foldl tailLabelNextTicks 117878001713 = 113202755300 := by
  decide +kernel
private def tailLabelChunk5 : List ℕ := [673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829]
private theorem tailLabelChunk5_verified :
    tailLabelSmallCheck 113202755300 tailLabelChunk5 = true ∧
    tailLabelChunk5.foldl tailLabelNextTicks 113202755300 = 109636643357 := by
  decide +kernel
private def tailLabelChunk6 : List ℕ := [839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009]
private theorem tailLabelChunk6_verified :
    tailLabelSmallCheck 109636643357 tailLabelChunk6 = true ∧
    tailLabelChunk6.foldl tailLabelNextTicks 109636643357 = 106807875932 := by
  decide +kernel
private def tailLabelChunk7 : List ℕ := [1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171]
private theorem tailLabelChunk7_verified :
    tailLabelSmallCheck 106807875932 tailLabelChunk7 = true ∧
    tailLabelChunk7.foldl tailLabelNextTicks 106807875932 = 104463343585 := by
  decide +kernel
private def tailLabelChunk8 : List ℕ := [1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327]
private theorem tailLabelChunk8_verified :
    tailLabelSmallCheck 104463343585 tailLabelChunk8 = true ∧
    tailLabelChunk8.foldl tailLabelNextTicks 104463343585 = 102485827748 := by
  decide +kernel
private def tailLabelChunk9 : List ℕ := [1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523]
private theorem tailLabelChunk9_verified :
    tailLabelSmallCheck 102485827748 tailLabelChunk9 = true ∧
    tailLabelChunk9.foldl tailLabelNextTicks 102485827748 = 100794648969 := by
  decide +kernel
private def tailLabelChunk10 : List ℕ := [1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697]
private theorem tailLabelChunk10_verified :
    tailLabelSmallCheck 100794648969 tailLabelChunk10 = true ∧
    tailLabelChunk10.foldl tailLabelNextTicks 100794648969 = 99299545796 := by
  decide +kernel
private def tailLabelChunk11 : List ℕ := [1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879]
private theorem tailLabelChunk11_verified :
    tailLabelSmallCheck 99299545796 tailLabelChunk11 = true ∧
    tailLabelChunk11.foldl tailLabelNextTicks 99299545796 = 97977691495 := by
  decide +kernel
private def tailLabelChunk12 : List ℕ := [1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081]
private theorem tailLabelChunk12_verified :
    tailLabelSmallCheck 97977691495 tailLabelChunk12 = true ∧
    tailLabelChunk12.foldl tailLabelNextTicks 97977691495 = 96799758082 := by
  decide +kernel
private def tailLabelChunk13 : List ℕ := [2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269]
private theorem tailLabelChunk13_verified :
    tailLabelSmallCheck 96799758082 tailLabelChunk13 = true ∧
    tailLabelChunk13.foldl tailLabelNextTicks 96799758082 = 95734049740 := by
  decide +kernel
private def tailLabelChunk14 : List ℕ := [2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437]
private theorem tailLabelChunk14_verified :
    tailLabelSmallCheck 95734049740 tailLabelChunk14 = true ∧
    tailLabelChunk14.foldl tailLabelNextTicks 95734049740 = 94762017688 := by
  decide +kernel
private def tailLabelChunk15 : List ℕ := [2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659]
private theorem tailLabelChunk15_verified :
    tailLabelSmallCheck 94762017688 tailLabelChunk15 = true ∧
    tailLabelChunk15.foldl tailLabelNextTicks 94762017688 = 93874107434 := by
  decide +kernel
private def tailLabelChunk16 : List ℕ := [2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803]
private theorem tailLabelChunk16_verified :
    tailLabelSmallCheck 93874107434 tailLabelChunk16 = true ∧
    tailLabelChunk16.foldl tailLabelNextTicks 93874107434 = 93052044351 := by
  decide +kernel
private def tailLabelChunk17 : List ℕ := [2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019]
private theorem tailLabelChunk17_verified :
    tailLabelSmallCheck 93052044351 tailLabelChunk17 = true ∧
    tailLabelChunk17.foldl tailLabelNextTicks 93052044351 = 92288808236 := by
  decide +kernel
private def tailLabelChunk18 : List ℕ := [3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229]
private theorem tailLabelChunk18_verified :
    tailLabelSmallCheck 92288808236 tailLabelChunk18 = true ∧
    tailLabelChunk18.foldl tailLabelNextTicks 92288808236 = 91583527975 := by
  decide +kernel
private def tailLabelChunk19 : List ℕ := [3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433]
private theorem tailLabelChunk19_verified :
    tailLabelSmallCheck 91583527975 tailLabelChunk19 = true ∧
    tailLabelChunk19.foldl tailLabelNextTicks 91583527975 = 90926040319 := by
  decide +kernel
private def tailLabelChunk20 : List ℕ := [3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613]
private theorem tailLabelChunk20_verified :
    tailLabelSmallCheck 90926040319 tailLabelChunk20 = true ∧
    tailLabelChunk20.foldl tailLabelNextTicks 90926040319 = 90309156695 := by
  decide +kernel
private def tailLabelChunk21 : List ℕ := [3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803]
private theorem tailLabelChunk21_verified :
    tailLabelSmallCheck 90309156695 tailLabelChunk21 = true ∧
    tailLabelChunk21.foldl tailLabelNextTicks 90309156695 = 89726302730 := by
  decide +kernel
private def tailLabelChunk22 : List ℕ := [3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007]
private theorem tailLabelChunk22_verified :
    tailLabelSmallCheck 89726302730 tailLabelChunk22 = true ∧
    tailLabelChunk22.foldl tailLabelNextTicks 89726302730 = 89176869644 := by
  decide +kernel
private def tailLabelChunk23 : List ℕ := [4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217]
private theorem tailLabelChunk23_verified :
    tailLabelSmallCheck 89176869644 tailLabelChunk23 = true ∧
    tailLabelChunk23.foldl tailLabelNextTicks 89176869644 = 88657060439 := by
  decide +kernel
private def tailLabelChunk24 : List ℕ := [4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421]
private theorem tailLabelChunk24_verified :
    tailLabelSmallCheck 88657060439 tailLabelChunk24 = true ∧
    tailLabelChunk24.foldl tailLabelNextTicks 88657060439 = 88164345980 := by
  decide +kernel
private def tailLabelChunk25 : List ℕ := [4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549]
private theorem tailLabelChunk25_verified :
    tailLabelSmallCheck 88164345980 tailLabelChunk25 = true ∧
    tailLabelChunk25.foldl tailLabelNextTicks 88164345980 = 87850493897 := by
  decide +kernel
private def tailLabelSuffix25 : List ℕ := tailLabelChunk25
private theorem tailLabelSuffix25_verified :
    tailLabelSmallCheck 88164345980 tailLabelSuffix25 = true := by
  exact tailLabelChunk25_verified.1

private def tailLabelSuffix24 : List ℕ := tailLabelChunk24 ++ tailLabelSuffix25
private theorem tailLabelSuffix24_verified :
    tailLabelSmallCheck 88657060439 tailLabelSuffix24 = true := by
  exact tailLabelCheck_join tailLabelChunk24_verified.1 tailLabelChunk24_verified.2 tailLabelSuffix25_verified

private def tailLabelSuffix23 : List ℕ := tailLabelChunk23 ++ tailLabelSuffix24
private theorem tailLabelSuffix23_verified :
    tailLabelSmallCheck 89176869644 tailLabelSuffix23 = true := by
  exact tailLabelCheck_join tailLabelChunk23_verified.1 tailLabelChunk23_verified.2 tailLabelSuffix24_verified

private def tailLabelSuffix22 : List ℕ := tailLabelChunk22 ++ tailLabelSuffix23
private theorem tailLabelSuffix22_verified :
    tailLabelSmallCheck 89726302730 tailLabelSuffix22 = true := by
  exact tailLabelCheck_join tailLabelChunk22_verified.1 tailLabelChunk22_verified.2 tailLabelSuffix23_verified

private def tailLabelSuffix21 : List ℕ := tailLabelChunk21 ++ tailLabelSuffix22
private theorem tailLabelSuffix21_verified :
    tailLabelSmallCheck 90309156695 tailLabelSuffix21 = true := by
  exact tailLabelCheck_join tailLabelChunk21_verified.1 tailLabelChunk21_verified.2 tailLabelSuffix22_verified

private def tailLabelSuffix20 : List ℕ := tailLabelChunk20 ++ tailLabelSuffix21
private theorem tailLabelSuffix20_verified :
    tailLabelSmallCheck 90926040319 tailLabelSuffix20 = true := by
  exact tailLabelCheck_join tailLabelChunk20_verified.1 tailLabelChunk20_verified.2 tailLabelSuffix21_verified

private def tailLabelSuffix19 : List ℕ := tailLabelChunk19 ++ tailLabelSuffix20
private theorem tailLabelSuffix19_verified :
    tailLabelSmallCheck 91583527975 tailLabelSuffix19 = true := by
  exact tailLabelCheck_join tailLabelChunk19_verified.1 tailLabelChunk19_verified.2 tailLabelSuffix20_verified

private def tailLabelSuffix18 : List ℕ := tailLabelChunk18 ++ tailLabelSuffix19
private theorem tailLabelSuffix18_verified :
    tailLabelSmallCheck 92288808236 tailLabelSuffix18 = true := by
  exact tailLabelCheck_join tailLabelChunk18_verified.1 tailLabelChunk18_verified.2 tailLabelSuffix19_verified

private def tailLabelSuffix17 : List ℕ := tailLabelChunk17 ++ tailLabelSuffix18
private theorem tailLabelSuffix17_verified :
    tailLabelSmallCheck 93052044351 tailLabelSuffix17 = true := by
  exact tailLabelCheck_join tailLabelChunk17_verified.1 tailLabelChunk17_verified.2 tailLabelSuffix18_verified

private def tailLabelSuffix16 : List ℕ := tailLabelChunk16 ++ tailLabelSuffix17
private theorem tailLabelSuffix16_verified :
    tailLabelSmallCheck 93874107434 tailLabelSuffix16 = true := by
  exact tailLabelCheck_join tailLabelChunk16_verified.1 tailLabelChunk16_verified.2 tailLabelSuffix17_verified

private def tailLabelSuffix15 : List ℕ := tailLabelChunk15 ++ tailLabelSuffix16
private theorem tailLabelSuffix15_verified :
    tailLabelSmallCheck 94762017688 tailLabelSuffix15 = true := by
  exact tailLabelCheck_join tailLabelChunk15_verified.1 tailLabelChunk15_verified.2 tailLabelSuffix16_verified

private def tailLabelSuffix14 : List ℕ := tailLabelChunk14 ++ tailLabelSuffix15
private theorem tailLabelSuffix14_verified :
    tailLabelSmallCheck 95734049740 tailLabelSuffix14 = true := by
  exact tailLabelCheck_join tailLabelChunk14_verified.1 tailLabelChunk14_verified.2 tailLabelSuffix15_verified

private def tailLabelSuffix13 : List ℕ := tailLabelChunk13 ++ tailLabelSuffix14
private theorem tailLabelSuffix13_verified :
    tailLabelSmallCheck 96799758082 tailLabelSuffix13 = true := by
  exact tailLabelCheck_join tailLabelChunk13_verified.1 tailLabelChunk13_verified.2 tailLabelSuffix14_verified

private def tailLabelSuffix12 : List ℕ := tailLabelChunk12 ++ tailLabelSuffix13
private theorem tailLabelSuffix12_verified :
    tailLabelSmallCheck 97977691495 tailLabelSuffix12 = true := by
  exact tailLabelCheck_join tailLabelChunk12_verified.1 tailLabelChunk12_verified.2 tailLabelSuffix13_verified

private def tailLabelSuffix11 : List ℕ := tailLabelChunk11 ++ tailLabelSuffix12
private theorem tailLabelSuffix11_verified :
    tailLabelSmallCheck 99299545796 tailLabelSuffix11 = true := by
  exact tailLabelCheck_join tailLabelChunk11_verified.1 tailLabelChunk11_verified.2 tailLabelSuffix12_verified

private def tailLabelSuffix10 : List ℕ := tailLabelChunk10 ++ tailLabelSuffix11
private theorem tailLabelSuffix10_verified :
    tailLabelSmallCheck 100794648969 tailLabelSuffix10 = true := by
  exact tailLabelCheck_join tailLabelChunk10_verified.1 tailLabelChunk10_verified.2 tailLabelSuffix11_verified

private def tailLabelSuffix9 : List ℕ := tailLabelChunk9 ++ tailLabelSuffix10
private theorem tailLabelSuffix9_verified :
    tailLabelSmallCheck 102485827748 tailLabelSuffix9 = true := by
  exact tailLabelCheck_join tailLabelChunk9_verified.1 tailLabelChunk9_verified.2 tailLabelSuffix10_verified

private def tailLabelSuffix8 : List ℕ := tailLabelChunk8 ++ tailLabelSuffix9
private theorem tailLabelSuffix8_verified :
    tailLabelSmallCheck 104463343585 tailLabelSuffix8 = true := by
  exact tailLabelCheck_join tailLabelChunk8_verified.1 tailLabelChunk8_verified.2 tailLabelSuffix9_verified

private def tailLabelSuffix7 : List ℕ := tailLabelChunk7 ++ tailLabelSuffix8
private theorem tailLabelSuffix7_verified :
    tailLabelSmallCheck 106807875932 tailLabelSuffix7 = true := by
  exact tailLabelCheck_join tailLabelChunk7_verified.1 tailLabelChunk7_verified.2 tailLabelSuffix8_verified

private def tailLabelSuffix6 : List ℕ := tailLabelChunk6 ++ tailLabelSuffix7
private theorem tailLabelSuffix6_verified :
    tailLabelSmallCheck 109636643357 tailLabelSuffix6 = true := by
  exact tailLabelCheck_join tailLabelChunk6_verified.1 tailLabelChunk6_verified.2 tailLabelSuffix7_verified

private def tailLabelSuffix5 : List ℕ := tailLabelChunk5 ++ tailLabelSuffix6
private theorem tailLabelSuffix5_verified :
    tailLabelSmallCheck 113202755300 tailLabelSuffix5 = true := by
  exact tailLabelCheck_join tailLabelChunk5_verified.1 tailLabelChunk5_verified.2 tailLabelSuffix6_verified

private def tailLabelSuffix4 : List ℕ := tailLabelChunk4 ++ tailLabelSuffix5
private theorem tailLabelSuffix4_verified :
    tailLabelSmallCheck 117878001713 tailLabelSuffix4 = true := by
  exact tailLabelCheck_join tailLabelChunk4_verified.1 tailLabelChunk4_verified.2 tailLabelSuffix5_verified

private def tailLabelSuffix3 : List ℕ := tailLabelChunk3 ++ tailLabelSuffix4
private theorem tailLabelSuffix3_verified :
    tailLabelSmallCheck 124554919260 tailLabelSuffix3 = true := by
  exact tailLabelCheck_join tailLabelChunk3_verified.1 tailLabelChunk3_verified.2 tailLabelSuffix4_verified

private def tailLabelSuffix2 : List ℕ := tailLabelChunk2 ++ tailLabelSuffix3
private theorem tailLabelSuffix2_verified :
    tailLabelSmallCheck 135406759408 tailLabelSuffix2 = true := by
  exact tailLabelCheck_join tailLabelChunk2_verified.1 tailLabelChunk2_verified.2 tailLabelSuffix3_verified

private def tailLabelSuffix1 : List ℕ := tailLabelChunk1 ++ tailLabelSuffix2
private theorem tailLabelSuffix1_verified :
    tailLabelSmallCheck 159150197600 tailLabelSuffix1 = true := by
  exact tailLabelCheck_join tailLabelChunk1_verified.1 tailLabelChunk1_verified.2 tailLabelSuffix2_verified

private def tailLabelSuffix0 : List ℕ := tailLabelChunk0 ++ tailLabelSuffix1
private theorem tailLabelSuffix0_verified :
    tailLabelSmallCheck 1000000000000 tailLabelSuffix0 = true := by
  exact tailLabelCheck_join tailLabelChunk0_verified.1 tailLabelChunk0_verified.2 tailLabelSuffix1_verified

set_option maxRecDepth 12000 in
private theorem tailFiniteLabelPrimes_eq : tailFiniteLabelPrimes = tailLabelSuffix0 := by
  decide +kernel

private theorem tailLabelSmallCheck_verified :
    tailLabelSmallCheck tailLabelTicksScale tailFiniteLabelPrimes = true := by
  rw [tailFiniteLabelPrimes_eq]
  exact tailLabelSuffix0_verified

private theorem tailLabelSmallCheck_sound {ticks : ℕ} {value : ℝ} {ps : List ℕ}
    (small : tailLabelSmallCheck ticks ps = true) (ordered : ps.Pairwise (· < ·))
    (odd : ∀ p ∈ ps, 2 < p) (upper : value ≤ (ticks : ℝ) / tailLabelTicksScale)
    {prime : ℕ} (member : prime ∈ ps) (primeLarge : 13 ≤ prime) :
    log (prime : ℝ) * (value * ((ps.filter (· < prime)).map sieveFactor).prod) ≤ 0.741 := by
  induction ps generalizing ticks value with
  | nil => simp at member
  | cons p rest ih =>
    obtain ⟨before, restOrdered⟩ := List.pairwise_cons.mp ordered
    obtain ⟨first, restCheck⟩ := Bool.and_eq_true_iff.mp small
    have pOdd := odd p (by simp)
    rcases List.mem_cons.mp member with rfl | later
    · have noSmaller : rest.filter (· < prime) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q occurrence
        exact fun selected => (not_lt_of_ge (before q occurrence).le) (of_decide_eq_true selected)
      simp only [List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, noSmaller,
        List.map_nil, List.prod_nil, mul_one]
      have certificate : 2 ^ prime.log2 ≤ prime ∧ ((ticks : ℚ) / tailLabelTicksScale) *
          (ordinaryRationalLog prime prime.log2 8).2 ≤ 0.741 := by
        simpa only [if_neg (not_lt.mpr primeLarge), decide_eq_true_eq] using first
      have logBound := (ordinaryRationalLog_sound certificate.1 8).2
      have lifted := (Rat.cast_le (K := ℝ)).mpr certificate.2
      push_cast at lifted
      norm_num at lifted
      have logNonneg : 0 ≤ log (prime : ℝ) := log_nonneg (by exact_mod_cast show 1 ≤ prime by omega)
      have scaledUpper : 0 ≤ (ticks : ℝ) / tailLabelTicksScale := by positivity
      calc
        _ ≤ log (prime : ℝ) * ((ticks : ℝ) / tailLabelTicksScale) := mul_le_mul_of_nonneg_left upper logNonneg
        _ ≤ 0.741 := (mul_le_mul_of_nonneg_right logBound scaledUpper).trans (by
          rw [mul_comm]
          norm_num at lifted ⊢
          exact lifted)
    · have pBefore := before prime later
      have pReal : (2 : ℝ) < p := by exact_mod_cast pOdd
      have factorNonneg : 0 ≤ sieveFactor p := by
        unfold sieveFactor
        exact sub_nonneg.mpr ((div_le_one (by linarith only [pReal])).mpr (by linarith only [pReal]))
      have bound : value * sieveFactor p ≤ (tailLabelNextTicks ticks p : ℝ) / tailLabelTicksScale := by
        have directed : (ticks : ℚ) * (1 - 1 / ((p : ℚ) - 1)) ≤ (tailLabelNextTicks ticks p : ℚ) :=
          Nat.le_ceil _
        have lifted := (Rat.cast_le (K := ℝ)).mpr directed
        push_cast at lifted
        calc
          _ ≤ ((ticks : ℝ) / tailLabelTicksScale) * sieveFactor p :=
            mul_le_mul_of_nonneg_right upper factorNonneg
          _ = ((ticks : ℝ) * sieveFactor p) / tailLabelTicksScale := by ring
          _ ≤ _ := div_le_div_of_nonneg_right lifted (by positivity)
      have inductionStep := ih restCheck restOrdered (fun q member => odd q (List.mem_cons_of_mem _ member)) bound later
      simpa only [List.filter_cons, decide_eq_true pBefore, ↓reduceIte, List.map_cons, List.prod_cons,
        mul_assoc] using inductionStep

/-- Directed finite certificate for the exact moving odd-prime product at
the small prime endpoints. -/
theorem tail_log_times_oddPrime_volume_small {p : ℕ} (prime : p.Prime)
    (lower : 13 ≤ p) (upper : p < 4559) :
    log (p : ℝ) * ordinaryPrimeVolumeBefore (p : ℝ) ≤ 0.741 := by
  classical
  let ps := tailFiniteLabelPrimes
  have exactList (q : ℕ) : q ∈ ps ↔ q.Prime ∧ 2 < q ∧ q < 4559 := by
    simp only [ps, tailFiniteLabelPrimes, List.mem_filter, Nat.blt_eq]
    constructor
    · rintro ⟨member, cap⟩
      obtain ⟨prime, odd⟩ := PsiFinite.baseFacts.prime q member
      exact ⟨prime, by have lower := prime.two_le; omega, cap⟩
    · rintro ⟨prime, above, cap⟩
      rcases prime.eq_two_or_odd with two | odd
      · omega
      · refine ⟨PsiFinite.baseFacts.complete q prime odd ?_, cap⟩
        have squared : q * q ≤ 4559 * 4559 := Nat.mul_le_mul cap.le cap.le
        exact squared.trans (by decide)
  have member : p ∈ ps := (exactList p).mpr ⟨prime, by omega, upper⟩
  have ordered : ps.Pairwise (· < ·) := PsiFinite.baseFacts.sorted.filter _
  have odd : ∀ q ∈ ps, 2 < q := fun q present => ((exactList q).mp present).2.1
  have price := tailLabelSmallCheck_sound (ticks := tailLabelTicksScale) (value := 1)
    tailLabelSmallCheck_verified ordered odd (by norm_num [tailLabelTicksScale]) member lower
  simp only [one_mul] at price
  have identity : ((ps.filter (· < p)).map sieveFactor).prod = ordinaryPrimeVolumeBefore (p : ℝ) := by
    unfold ordinaryPrimeVolumeBefore
    rw [show ⌈(p : ℝ)⌉₊ = p by simp]
    have setEq : (ps.filter (· < p)).toFinset = (range (p + 1)).filter
        (fun q : ℕ => 2 < q ∧ q.Prime ∧ (q : ℝ) < p) := by
      ext q
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, exactList,
        mem_filter, mem_range, Nat.cast_lt]
      constructor
      · rintro ⟨⟨qPrime, qAbove, _⟩, qp⟩
        exact ⟨by omega, qAbove, qPrime, qp⟩
      · rintro ⟨_, qAbove, qPrime, qp⟩
        exact ⟨⟨qPrime, qAbove, qp.trans upper⟩, qp⟩
    rw [← setEq]
    exact (List.prod_toFinset _ ((ordered.imp fun lt => ne_of_lt lt).filter _)).symm
  rwa [identity] at price

#print axioms tail_log_times_oddPrime_volume_small

end UnifiedSievePilot
