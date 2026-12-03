import SwitchedRadialLogTicks
import PilotMarkedPrimeTrial
import Mathlib.Data.List.Sort

namespace UnifiedSievePilot

open Finset Real

def switchedRadialPrimeList : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
    67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
    157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
    257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
    367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
    467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593,
    599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
    709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
    829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953,
    967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
    1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213,
    1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321,
    1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481,
    1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601,
    1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733,
    1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
    1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017,
    2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143,
    2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297,
    2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
    2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593,
    2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713,
    2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851,
    2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011,
    3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181,
    3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323,
    3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467,
    3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607,
    3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739,
    3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907,
    3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049,
    4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211,
    4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349,
    4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513,
    4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem switchedRadialPrimeList_matches :
    markedBandPrimesFast 1 1 4617 = switchedRadialPrimeList := by
  decide +kernel

theorem mem_switchedRadialPrimeList {p : ℕ} :
    p ∈ switchedRadialPrimeList ↔ p.Prime ∧ p ≤ 4617 := by
  rw [← switchedRadialPrimeList_matches, markedBandPrimesFast_eq, mem_markedBandPrimes]
  constructor
  · rintro ⟨_, _, upper, prime⟩
    exact ⟨prime, upper⟩
  · rintro ⟨prime, upper⟩
    exact ⟨prime.one_lt, prime.one_lt, upper, prime⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem switchedRadialPrimeList_sorted :
    switchedRadialPrimeList.Pairwise (· < ·) := by decide +kernel

def switchedRadialReciprocalTick (p : ℕ) : ℕ :=
  (switchedRadialTick + p - 1) / p

private theorem switchedRadialReciprocalTick_sound {p : ℕ} (positive : 0 < p) :
    (1 : ℝ) / p ≤ (switchedRadialReciprocalTick p : ℝ) / switchedRadialTick := by
  let up := switchedRadialTick + p - 1
  have split := Nat.div_add_mod up p
  rw [Nat.mul_comm p] at split
  have remainder := Nat.mod_lt up positive
  have cross : switchedRadialTick ≤ up / p * p := by
    dsimp [up] at split remainder ⊢
    omega
  have scalePositive : (0 : ℝ) < switchedRadialTick := by norm_num [switchedRadialTick]
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr positive) scalePositive).mpr
  rw [one_mul]
  exact_mod_cast cross

/-- The six finite heights of the compressed, decreasing radial envelope. -/
def switchedRadialFiniteHeight (p : ℕ) : ℕ :=
  if p < 127 then 296423801300000
  else if p < 211 then 283551643200000
  else if p < 331 then 278593077900000
  else if p < 701 then 272672779400000
  else if p < 1823 then 268482300700000
  else 265244374700000

private def checkPrimeHeights (cumulative : ℕ) : List ℕ → Bool
  | [] => true
  | p :: later =>
    let next := cumulative + switchedRadialReciprocalTick p
    (if p < 79 then true else
      (switchedRadialTick ≤ switchedRadialLogTicks p 1) &&
        (next ≤ switchedRadialFiniteHeight p + switchedRadialLogLogTicks p)) &&
      checkPrimeHeights next later

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem checkPilotPrimeHeights : checkPrimeHeights 0 switchedRadialPrimeList = true := by
  decide +kernel

private theorem checkPrimeHeights_sound {primes : List ℕ} {cumulative p : ℕ}
    (ordered : primes.Pairwise (· < ·)) (checked : checkPrimeHeights cumulative primes = true)
    (member : p ∈ primes) (lower : 79 ≤ p) :
    switchedRadialTick ≤ switchedRadialLogTicks p 1 ∧
      cumulative + (((primes.filter fun q => q ≤ p).map switchedRadialReciprocalTick).sum) ≤
        switchedRadialFiniteHeight p + switchedRadialLogLogTicks p := by
  induction primes generalizing cumulative with
  | nil => simp at member
  | cons head tail ih =>
    have orderedHead := (List.pairwise_cons.mp ordered).1
    have orderedTail := (List.pairwise_cons.mp ordered).2
    simp only [checkPrimeHeights, Bool.and_eq_true] at checked
    rcases List.mem_cons.mp member with same | later
    · subst head
      have inside := checked.1
      simp only [ite_eq_right (not_lt_of_ge lower), Bool.and_eq_true, decide_eq_true_eq] at inside
      have empty : tail.filter (fun q => decide (q ≤ p)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q occurs
        simp [not_le_of_gt (orderedHead q occurs)]
      simpa [List.filter_cons, empty] using inside
    · have orderedToP := (orderedHead p later).le
      have tailBound := ih orderedTail checked.2 later
      simpa [List.filter_cons, orderedToP, Nat.add_assoc] using tailBound

noncomputable def switchedRadialShortPrimePrefix (cap : ℕ) : ℝ :=
  ∑ p ∈ (range (cap + 1)).filter Nat.Prime, (1 : ℝ) / p

/-- An exact one-sided certificate for the actual reciprocal-prime sum
at each prime in the pilot's finite radial prefix. -/
theorem switchedRadialPrimePrefix_height {p : ℕ}
    (prime : p.Prime) (lower : 79 ≤ p) (upper : p ≤ 4617) :
    switchedRadialShortPrimePrefix p - log (log (p : ℝ)) ≤
      (switchedRadialFiniteHeight p : ℝ) / switchedRadialTick := by
  let primes := switchedRadialPrimeList.filter fun q => q ≤ p
  have nodup : primes.Nodup := (switchedRadialPrimeList_sorted.imp (fun h => Nat.ne_of_lt h)).nodup.filter _
  have same : (range (p + 1)).filter Nat.Prime = primes.toFinset := by
    ext q
    simp only [mem_filter, mem_range, List.mem_toFinset, primes, List.mem_filter,
      decide_eq_true_eq, mem_switchedRadialPrimeList, Nat.lt_succ_iff]
    exact ⟨fun ⟨below, isPrime⟩ => ⟨⟨isPrime, below.trans upper⟩, below⟩,
      fun ⟨⟨isPrime, _⟩, below⟩ => ⟨below, isPrime⟩⟩
  have comparison :
      switchedRadialShortPrimePrefix p ≤
        (((primes.map switchedRadialReciprocalTick).sum : ℕ) : ℝ) / switchedRadialTick := by
    rw [← List.sum_toFinset _ nodup, Nat.cast_sum, Finset.sum_div]
    unfold switchedRadialShortPrimePrefix
    rw [same]
    apply sum_le_sum
    intro q member
    have inPrimes := (List.mem_filter.mp (List.mem_toFinset.mp member)).1
    exact switchedRadialReciprocalTick_sound (mem_switchedRadialPrimeList.mp inPrimes).1.pos
  obtain ⟨inner, exactTest⟩ :=
    checkPrimeHeights_sound switchedRadialPrimeList_sorted checkPilotPrimeHeights
      (mem_switchedRadialPrimeList.mpr ⟨prime, upper⟩) lower
  rw [zero_add] at exactTest
  have castTest : (((primes.map switchedRadialReciprocalTick).sum : ℕ) : ℝ) ≤
      (switchedRadialFiniteHeight p : ℝ) + switchedRadialLogLogTicks p := by exact_mod_cast exactTest
  have scaledTest := div_le_div_of_nonneg_right castTest (by positivity : (0 : ℝ) ≤ switchedRadialTick)
  rw [add_div] at scaledTest
  linarith only [comparison, scaledTest, switchedRadialLogLogTicks_sound prime.one_le inner]

set_option maxRecDepth 15000 in
/-- The finite envelope applies between primes as well. Its finite jumps lie
at actual primes, while the logarithmic term grows between those jumps. -/
theorem switchedRadialPrimePrefix_real_height {x : ℝ} (lower : 79 ≤ x) (upper : x ≤ 4617) :
    switchedRadialShortPrimePrefix ⌊x⌋₊ - log (log x) ≤
      (switchedRadialFiniteHeight ⌊x⌋₊ : ℝ) / switchedRadialTick := by
  let cap := ⌊x⌋₊
  have capLower : 79 ≤ cap := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mpr lower
  have capAbove : (cap : ℝ) ≤ x := Nat.floor_le (by linarith)
  have capUpper : cap ≤ 4617 := by exact_mod_cast capAbove.trans upper
  let primes := (range (cap + 1)).filter Nat.Prime
  have memPrimes (p : ℕ) : p ∈ primes ↔ p ≤ cap ∧ p.Prime := by simp [primes, Nat.lt_succ_iff]
  have nonempty : primes.Nonempty := ⟨79, (memPrimes 79).mpr ⟨capLower, by decide⟩⟩
  let prime := primes.max' nonempty
  have primeMem := (memPrimes prime).mp (Finset.max'_mem primes nonempty)
  have primeLower : 79 ≤ prime := Finset.le_max' primes 79 ((memPrimes 79).mpr ⟨capLower, by decide⟩)
  have isMaximum {p : ℕ} (pCap : p ≤ cap) (primeP : p.Prime) : p ≤ prime :=
    Finset.le_max' primes p ((memPrimes p).mpr ⟨pCap, primeP⟩)
  have same : primes = (range (prime + 1)).filter Nat.Prime := by
    ext p
    rw [memPrimes]
    simp only [mem_filter, mem_range, Nat.lt_succ_iff]
    exact ⟨fun ⟨pCap, primeP⟩ => ⟨isMaximum pCap primeP, primeP⟩,
      fun ⟨below, primeP⟩ => ⟨below.trans primeMem.1, primeP⟩⟩
  have cutSame {cut : ℕ} (cutPrime : cut.Prime) : (cap < cut) = (prime < cut) := by
    apply propext
    refine ⟨fun before => primeMem.1.trans_lt before, fun before => ?_⟩
    by_contra! after
    exact (not_le_of_gt before) (isMaximum after cutPrime)
  have heightSame : switchedRadialFiniteHeight cap = switchedRadialFiniteHeight prime := by
    have first := Iff.of_eq (cutSame (by decide : Nat.Prime 127))
    have second := Iff.of_eq (cutSame (by decide : Nat.Prime 211))
    have third := Iff.of_eq (cutSame (by decide : Nat.Prime 331))
    have fourth := Iff.of_eq (cutSame (by decide : Nat.Prime 701))
    have fifth := Iff.of_eq (cutSame (by decide : Nat.Prime 1823))
    unfold switchedRadialFiniteHeight
    by_cases a : cap < 127
    · rw [if_pos a, if_pos (first.mp a)]
    rw [if_neg a, if_neg (mt first.mpr a)]
    by_cases b : cap < 211
    · rw [if_pos b, if_pos (second.mp b)]
    rw [if_neg b, if_neg (mt second.mpr b)]
    by_cases c : cap < 331
    · rw [if_pos c, if_pos (third.mp c)]
    rw [if_neg c, if_neg (mt third.mpr c)]
    by_cases d : cap < 701
    · rw [if_pos d, if_pos (fourth.mp d)]
    rw [if_neg d, if_neg (mt fourth.mpr d)]
    by_cases e : cap < 1823
    · rw [if_pos e, if_pos (fifth.mp e)]
    · rw [if_neg e, if_neg (mt fifth.mpr e)]
  have castPrime : (79 : ℝ) ≤ prime := by exact_mod_cast primeLower
  have primeLeX : (prime : ℝ) ≤ x :=
    (show (prime : ℝ) ≤ cap by exact_mod_cast primeMem.1).trans capAbove
  have logPrimePositive : 0 < log (prime : ℝ) := log_pos (by linarith)
  have logLogBound := log_le_log logPrimePositive (log_le_log (by linarith : (0 : ℝ) < prime) primeLeX)
  have actualPrice := switchedRadialPrimePrefix_height primeMem.2 primeLower (primeMem.1.trans capUpper)
  change switchedRadialShortPrimePrefix cap - log (log x) ≤ _
  have priceSame : switchedRadialShortPrimePrefix cap = switchedRadialShortPrimePrefix prime := by
    unfold switchedRadialShortPrimePrefix
    change (∑ q ∈ primes, (1 : ℝ) / q) = _
    rw [same]
  rw [heightSame, priceSame]
  exact (sub_le_sub_left logLogBound _).trans actualPrice

theorem switchedRadialPrefix_73_tight :
    (1.75656554702299 : ℝ) ≤ switchedRadialShortPrimePrefix 73 ∧
      switchedRadialShortPrimePrefix 73 ≤ 1.756565547023 := by
  norm_num [switchedRadialShortPrimePrefix, Finset.sum_filter, Finset.sum_range_succ]

theorem switchedRadialPrefix_before_79 {x : ℝ} (lower : 77 ≤ x) (upper : x < 79) :
    switchedRadialShortPrimePrefix ⌊x⌋₊ - log (log x) ≤
      (switchedRadialFiniteHeight ⌊x⌋₊ : ℝ) / switchedRadialTick := by
  have nonnegative : 0 ≤ x := by linarith
  have floorLower : 77 ≤ ⌊x⌋₊ := (Nat.le_floor_iff nonnegative).mpr lower
  have floorUpper : ⌊x⌋₊ < 79 := (Nat.floor_lt nonnegative).mpr upper
  have extension₁ : (range (77 + 1)).filter Nat.Prime = (range (73 + 1)).filter Nat.Prime := by decide +kernel
  have extension₂ : (range (78 + 1)).filter Nat.Prime = (range (73 + 1)).filter Nat.Prime := by decide +kernel
  have heightSame : switchedRadialFiniteHeight ⌊x⌋₊ = 296423801300000 := by
    simp [switchedRadialFiniteHeight, show ⌊x⌋₊ < 127 by omega]
  have same : switchedRadialShortPrimePrefix ⌊x⌋₊ = switchedRadialShortPrimePrefix 73 := by
    unfold switchedRadialShortPrimePrefix
    rcases (show ⌊x⌋₊ = 77 ∨ ⌊x⌋₊ = 78 by omega) with first | next
    · rw [first, extension₁]
    · rw [next, extension₂]
  have logLower :=
    switchedRadialLogLogTicks_sound (p := 77) (by decide) (by decide +kernel)
  have numberBound : (1.465 : ℝ) ≤ (switchedRadialLogLogTicks 77 : ℝ) / switchedRadialTick := by
    have intBound : 1465 * switchedRadialTick ≤ 1000 * switchedRadialLogLogTicks 77 := by decide +kernel
    have castBound : (1465 : ℝ) * switchedRadialTick ≤ 1000 * (switchedRadialLogLogTicks 77 : ℝ) := by
      exact_mod_cast intBound
    have scalePositive : (0 : ℝ) < switchedRadialTick := by norm_num [switchedRadialTick]
    apply (le_div_iff₀ scalePositive).mpr
    norm_num at *
    linarith
  have logLogBound := log_le_log (log_pos (by norm_num : (1 : ℝ) < 77))
    (log_le_log (by norm_num : (0 : ℝ) < 77) lower)
  rw [same, heightSame]
  have height : (((296423801300000 : ℕ) : ℝ) / switchedRadialTick) =
      (0.2964238013 : ℝ) := by norm_num [switchedRadialTick]
  rw [height]
  linarith only [switchedRadialPrefix_73_tight.2, numberBound.trans (logLower.trans logLogBound)]

theorem switchedRadialFinitePrefix_height {x : ℝ} (lower : 77 ≤ x) (upper : x ≤ 4617) :
    switchedRadialShortPrimePrefix ⌊x⌋₊ - log (log x) ≤
      (switchedRadialFiniteHeight ⌊x⌋₊ : ℝ) / switchedRadialTick := by
  rcases le_or_gt (79 : ℝ) x with after | before
  · exact switchedRadialPrimePrefix_real_height after upper
  · exact switchedRadialPrefix_before_79 lower before

#print axioms switchedRadialPrimePrefix_height
#print axioms switchedRadialPrimePrefix_real_height
#print axioms switchedRadialFinitePrefix_height

end UnifiedSievePilot
