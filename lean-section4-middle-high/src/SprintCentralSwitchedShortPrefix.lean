import SprintCentralSwitchedVolume
import SprintCentralSwitchedShortAbel
import SprintCentralAbelMertensNumber
import SprintTailSwitchedRadialReciprocal

namespace UnifiedSievePilot

open Real Set Finset ChenSections ChenSections.MiddleRevised ChenSections.SectionFour
  ChenSections.LowerRowProof
open private centralMertens_basePrimes centralMertens_extraPrimes centralMertens_baseUnit
  centralMertens_extraUnit centralMertens_notePrimes centralMertens_notePrimes_nodup
  centralMertens_notePrimes_prime centralMertens_baseUnits_lower centralMertens_extraUnits_lower
  centralMertens_baseUnit_le centralMertens_extraUnit_le from SprintCentralAbelMertensNumber
open private centralSwitched_mertensAnchor_log_le centralSwitched_prefix_log_product
  centralSwitched_closedMertensReciprocal_pos primeLoss_prefix_increment_le
  from SprintCentralSwitchedVolume

private theorem centralSwitched_finitePrimeLoss {x : ℝ} (lower : 4500 ≤ x) :
    eulerMascheroniConstant - ∑ prime ∈ Nat.primesLE ⌊x⌋₊, primeLoss prime ≤ 0.261512 := by
  have baseNodup : centralMertens_basePrimes.Nodup :=
    centralMertens_notePrimes_nodup.filter _
  have extraNodup : centralMertens_extraPrimes.Nodup :=
    centralMertens_notePrimes_nodup.filter _
  have separate : Disjoint centralMertens_basePrimes.toFinset centralMertens_extraPrimes.toFinset := by
    apply Finset.disjoint_left.mpr
    intro prime old extra
    simp only [List.mem_toFinset, centralMertens_basePrimes, centralMertens_extraPrimes,
      List.mem_filter, decide_eq_true_eq] at old extra
    exact (not_lt_of_ge old.2) extra.2
  have floorLower : (4500 : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast lower)
  have checked : centralMertens_notePrimes.all (fun prime => decide (prime ≤ 4500)) = true := by
    decide +kernel
  have subset : centralMertens_basePrimes.toFinset ∪ centralMertens_extraPrimes.toFinset ⊆
      Nat.primesLE ⌊x⌋₊ := by
    intro prime member
    have listed : prime ∈ centralMertens_notePrimes := by
      rcases Finset.mem_union.mp member with base | extra
      · exact List.mem_of_mem_filter (List.mem_toFinset.mp base)
      · exact List.mem_of_mem_filter (List.mem_toFinset.mp extra)
    exact Nat.mem_primesLE.mpr ⟨(of_decide_eq_true (List.all_eq_true.mp checked prime listed)).trans
      floorLower, centralMertens_notePrimes_prime listed⟩
  have allLoss := Finset.sum_le_sum_of_subset_of_nonneg subset (fun prime _ _ => (loss_bounds prime).1)
  rw [sum_union separate] at allLoss
  have baseRounded : (315679077639 : ℝ) ≤ ∑ prime ∈ centralMertens_basePrimes.toFinset,
      (centralMertens_baseUnit prime : ℝ) := by
    rw [← Nat.cast_sum, List.sum_toFinset _ baseNodup]
    exact_mod_cast centralMertens_baseUnits_lower
  have original : (315679077639 : ℝ) / 10^12 ≤ ∑ prime ∈ centralMertens_basePrimes.toFinset,
      primeLoss prime := by
    refine (div_le_div_of_nonneg_right baseRounded (by norm_num)).trans ?_
    rw [sum_div]
    exact sum_le_sum (fun prime member => centralMertens_baseUnit_le prime
      (centralMertens_notePrimes_prime (List.mem_filter.mp (List.mem_toFinset.mp member)).1))
  have extraRounded : (27000000000 : ℝ) ≤ ∑ prime ∈ centralMertens_extraPrimes.toFinset,
      (centralMertens_extraUnit prime : ℝ) := by
    rw [← Nat.cast_sum, List.sum_toFinset _ extraNodup]
    exact_mod_cast centralMertens_extraUnits_lower
  have extra : (27000000000 : ℝ) / 10^15 ≤ ∑ prime ∈ centralMertens_extraPrimes.toFinset,
      primeLoss prime := by
    refine (div_le_div_of_nonneg_right extraRounded (by norm_num)).trans ?_
    rw [sum_div]
    exact sum_le_sum (fun prime member => centralMertens_extraUnit_le prime
      (centralMertens_notePrimes_prime (List.mem_filter.mp (List.mem_toFinset.mp member)).1))
  linarith only [EulerGamma.gamma_bounds.2, allLoss, original, extra]

/-- At the physical Rosser range, the same directed losses sharpen the
signed short-column discrepancy by a uniform 0.000058. -/
theorem centralSwitched_shortDefect_early {u : ℝ} (lower : 4500 ≤ exp u)
    (upper : exp u ≤ 2511434) :
    upperShortLogDefect 0.26157 u ≤ 2 * exp (-u / 2) / u - 0.000058 := by
  have positive : 0 < u := one_lt_exp_iff.mp (by linarith only [lower])
  have root : sqrt (exp u) = exp (u / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos (exp_pos _), log_exp]
    congr 1
    ring
  let allowance := 2 * exp (-u / 2) / u
  have allowanceNonnegative : 0 ≤ allowance := by dsimp [allowance]; positivity
  have logarithm :=
    log_le_log (centralSwitched_closedMertensReciprocal_pos (exp u))
      (centralSwitched_rosserProduct_upper lower upper)
  have factored :
      exp eulerMascheroniConstant * log (exp u) +
        2 * exp eulerMascheroniConstant / sqrt (exp u) =
      exp eulerMascheroniConstant * u * (1 + allowance) := by
    unfold allowance
    rw [log_exp, root, show -u / 2 = -(u / 2) by ring, exp_neg]
    field_simp [positive.ne', (exp_pos (u / 2)).ne']
  rw [factored, log_mul (mul_pos (exp_pos _) positive).ne'
    (by linarith only [allowanceNonnegative] : 1 + allowance ≠ 0),
    log_mul (exp_pos _).ne' positive.ne', log_exp, centralSwitched_prefix_log_product] at logarithm
  have logSmall : log (1 + allowance) ≤ allowance := by
    linarith only [log_le_sub_one_of_pos (by linarith only [allowanceNonnegative] : 0 < 1 + allowance)]
  have finite := centralSwitched_finitePrimeLoss lower
  change shortReciprocalPrefix (exp u) - log u - 0.26157 ≤ allowance - 0.000058
  change shortReciprocalPrefix (exp u) + _ ≤ _ at logarithm
  linarith only [logarithm, logSmall, finite]

theorem centralSwitched_shortDefect_medium [GeneralizedRiemannHypothesis] {u : ℝ}
    (lower : 2511434 ≤ exp u) :
    upperShortLogDefect 0.26157 u ≤ 0.000142 := by
  have floorLower : 2511434 ≤ ⌊exp u⌋₊ := Nat.le_floor (by exact_mod_cast lower)
  have anchorFloor : ⌊(2511434 : ℝ)⌋₊ = (2511434 : ℕ) := by norm_num
  have losses :
      (∑ p ∈ Nat.primesLE ⌊exp u⌋₊, primeLoss p) ≤
        (∑ p ∈ Nat.primesLE ⌊(2511434 : ℝ)⌋₊, primeLoss p) + 2 / (2511434 : ℝ) := by
    rw [anchorFloor]
    exact primeLoss_prefix_increment_le (by decide) floorLower
  have mass := centralAbel_harmonic_wide_le (by norm_num : (2500000 : ℝ) ≤ 2511434) lower
  have prefixSplit := centralHarmonicPrefix_add_mass lower
  have anchorLog := centralSwitched_mertensAnchor_log_le
  rw [centralSwitched_prefix_log_product] at anchorLog
  have productLog : centralHarmonicPrefix (exp u) + ∑ p ∈ Nat.primesLE ⌊exp u⌋₊, primeLoss p ≤
      eulerMascheroniConstant + log u + 0.0002 := by
    rw [log_exp] at mass
    linarith only [anchorLog, prefixSplit, mass, losses]
  have finite := centralSwitched_finitePrimeLoss ((by norm_num : (4500 : ℝ) ≤ 2511434).trans lower)
  change centralHarmonicPrefix (exp u) - log u - 0.26157 ≤ 0.000142
  linarith only [productLog, finite]

private theorem centralSwitched_shortDefect_high_actual [GeneralizedRiemannHypothesis] {u : ℝ}
    (lower : 21 ≤ u) :
    upperShortLogDefect 0.26157 u ≤ 0.14 * u * exp (-u / 2) - 0.000058 := by
  have logBillion : log (10 ^ 9 : ℝ) ≤ 21 := by
    rw [log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [switchedPilot_longLogTen.2]
  have above : (10 ^ 9 : ℝ) ≤ exp u :=
    (log_le_iff_le_exp (by norm_num)).mp (logBillion.trans lower)
  have exactFee := (abs_le.mp (centralHarmonicPrefix_abs_defect above)).2
  rw [log_exp, sqrt_eq_rpow, rpow_def_of_pos (exp_pos _), log_exp] at exactFee
  have leading : (3 * u + 6) / (8 * π) ≤ 0.14 * u := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * π)).2
    have scale := mul_le_mul_of_nonneg_right
      (show (3.1415 : ℝ) ≤ π by linarith only [pi_gt_d4])
      (show 0 ≤ 8 * (0.14 * u) by linarith only [lower])
    nlinarith only [scale, lower]
  have factor :
      (3 * u + 6) / (8 * π * exp (u * (1 / 2))) =
      ((3 * u + 6) / (8 * π)) * exp (-u / 2) := by
    rw [show u * (1 / 2 : ℝ) = u / 2 by ring, show -u / 2 = -(u / 2) by ring,
      exp_neg, div_mul_eq_div_div, div_eq_mul_inv]
  rw [factor] at exactFee
  have scaled := mul_le_mul_of_nonneg_right leading (exp_pos (-u / 2)).le
  change centralHarmonicPrefix (exp u) - log u - 0.26157 ≤ _
  linarith only [exactFee, scaled, centralMertensConstant_le]

private theorem centralSwitched_shortDefect_decay {lower u : ℝ} (positive : 2 ≤ lower)
    (ordered : lower ≤ u) :
    0.14 * u * exp (-u / 2) ≤ 0.14 * lower * exp (-lower / 2) := by
  have compared := sprintTailRadialReciprocalFee_antitone positive (positive.trans ordered) ordered
  unfold sprintTailRadialReciprocalFee at compared
  nlinarith only [compared]

theorem centralSwitched_shortDefect_upper21 [GeneralizedRiemannHypothesis] {u : ℝ}
    (lower : 21 ≤ u) : upperShortLogDefect 0.26157 u ≤ 0.00003 := by
  have enclosure := (ordinaryRationalExp_sound (argument := (10.5 : ℚ)) (scale := 12)
    (terms := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at enclosure
  have anchor : 36000 ≤ exp (10.5 : ℝ) := by linarith only [enclosure]
  have cap : 0.14 * 21 * exp (-(21 : ℝ) / 2) ≤ 0.000088 := by
    rw [show -(21 : ℝ) / 2 = -10.5 by norm_num, exp_neg, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) anchor).trans (by norm_num)
  have compared := centralSwitched_shortDefect_decay (by norm_num : (2 : ℝ) ≤ 21) lower
  linarith only [centralSwitched_shortDefect_high_actual lower, compared, cap]

theorem centralSwitched_shortDefect_upper24 [GeneralizedRiemannHypothesis] {u : ℝ}
    (lower : 24 ≤ u) : upperShortLogDefect 0.26157 u ≤ 0 := by
  have enclosure := (ordinaryRationalExp_sound (argument := (12 : ℚ)) (scale := 12)
    (terms := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at enclosure
  have anchor : 160000 ≤ exp (12 : ℝ) := by linarith only [enclosure]
  have cap : 0.14 * 24 * exp (-(24 : ℝ) / 2) ≤ 0.000058 := by
    rw [show -(24 : ℝ) / 2 = -12 by norm_num, exp_neg, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) anchor).trans (by norm_num)
  have compared := centralSwitched_shortDefect_decay (by norm_num : (2 : ℝ) ≤ 24) lower
  linarith only [centralSwitched_shortDefect_high_actual (by linarith only [lower]), compared, cap]

#print axioms centralSwitched_shortDefect_early
#print axioms centralSwitched_shortDefect_medium
#print axioms centralSwitched_shortDefect_upper21
#print axioms centralSwitched_shortDefect_upper24

end UnifiedSievePilot
