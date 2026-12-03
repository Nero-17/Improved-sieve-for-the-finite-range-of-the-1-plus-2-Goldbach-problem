import SprintCentralAbelFiniteBase

/-! Finite low-prefix certificate from the audited R009 gate proof. -/

open Real Set Finset ChenSections.LowerRowProof

namespace ChenSections.SectionFour

noncomputable section

open ShortReciprocalCertificate (scaledWeight)

/- The adjacent endpoints are checked by the kernel against the true base prime table.
   Entries after the last endpoint repeat 24588 to complete the last block. -/
private def centralShortEndpoints : List ℕ :=
  [4559, 4619, 4670, 4739, 4807, 4876, 4919, 4953, 5005, 5074, 5135, 5204,
   5265, 5317, 5369, 5403, 5438, 5490, 5551, 5612, 5664, 5734, 5796, 5857,
   5936, 6024, 6077, 6139, 6210, 6271, 6342, 6431, 6529, 6591, 6671, 6734,
   6814, 6885, 6975, 7064, 7163, 7244, 7334, 7415, 7460, 7505, 7550, 7622,
   7712, 7803, 7885, 7975, 8057, 8111, 8175, 8238, 8311, 8384, 8448, 8521,
   8557, 8603, 8648, 8703, 8767, 8849, 8932, 9005, 9079, 9162, 9245, 9337,
   9411, 9494, 9614, 9707, 9809, 9921, 10042, 10145, 10256, 10369, 10500, 10622,
   10725, 10837, 10922, 11025, 11110, 11194, 11288, 11382, 11458, 11533, 11618, 11684,
   11731, 11778, 11806, 11844, 11910, 11966, 12032, 12089, 12146, 12212, 12278, 12354,
   12420, 12487, 12553, 12648, 12762, 12867, 12963, 13068, 13192, 13326, 13432, 13537,
   13633, 13719, 13825, 13931, 14056, 14162, 14258, 14335, 14393, 14441, 14508, 14566,
   14653, 14720, 14788, 14894, 15010, 15097, 15184, 15272, 15378, 15514, 15651, 15797,
   15953, 16109, 16276, 16432, 16560, 16677, 16805, 16903, 17001, 17108, 17226, 17334,
   17432, 17550, 17668, 17787, 17895, 17994, 18132, 18270, 18428, 18587, 18746, 18875,
   18974, 19053, 19122, 19182, 19231, 19280, 19340, 19389, 19429, 19488, 19587, 19697,
   19756, 19836, 19905, 19975, 20054, 20154, 20274, 20383, 20493, 20603, 20703, 20773,
   20872, 20932, 21012, 21092, 21182, 21282, 21373, 21443, 21533, 21643, 21763, 21884,
   22025, 22135, 22297, 22458, 22599, 22720, 22861, 23003, 23124, 23296, 23458, 23590,
   23722, 23874, 24047, 24240, 24474, 24588]

private def centralShortEndpoint (index : ℕ) : ℕ :=
  centralShortEndpoints.getD index 24588

private def centralShortPrimes (stop : ℕ) : List ℕ :=
  2 :: PsiFinite.basePrimes.filter (fun p => Nat.ble p stop)

private theorem centralShortPrimes_toFinset {stop : ℕ}
    (lower : 2 ≤ stop) (upper : stop ≤ 24588) :
    (centralShortPrimes stop).toFinset = (Finset.Icc 0 stop).filter Nat.Prime := by
  ext p
  simp only [List.mem_toFinset, centralShortPrimes, List.mem_cons, List.mem_filter, Nat.ble_eq,
    Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and]
  constructor
  · rintro (rfl | ⟨member, atMost⟩)
    · exact ⟨lower, Nat.prime_two⟩
    · exact ⟨atMost, (PsiFinite.baseFacts.prime p member).1⟩
  · rintro ⟨atMost, prime⟩
    rcases prime.eq_two_or_odd with two | odd
    · exact Or.inl two
    · have bounded := atMost.trans upper
      have covered : p * p ≤ PsiFinite.baseCover :=
        (Nat.mul_le_mul bounded bounded).trans (by decide)
      exact Or.inr ⟨PsiFinite.baseFacts.complete p prime odd covered, atMost⟩

private theorem centralShortPrimes_nodup (stop : ℕ) : (centralShortPrimes stop).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro member
    have odd := (PsiFinite.baseFacts.prime 2 (List.mem_filter.mp member).1).2
    norm_num at odd
  · exact (PsiFinite.baseFacts.sorted.imp fun less => ne_of_lt less).filter _

private def centralShortLower (stop : ℕ) : ℚ :=
  let primes := centralShortPrimes stop
  (((primes.map scaledWeight).sum : ℚ) - primes.length) / 1000000000000000

/-- The upper reciprocal sum obtained from integer ceiling weights on the base prime table. -/
def centralShortPrefixUpper (stop : ℕ) : ℚ :=
  (((centralShortPrimes stop).map scaledWeight).sum : ℚ) / 1000000000000000

private theorem centralShortPrefix_bounds {stop : ℕ} (lower : 2 ≤ stop) (upper : stop ≤ 24588) :
    (centralShortLower stop : ℝ) ≤ shortReciprocalPrefix (stop : ℝ) ∧
      shortReciprocalPrefix (stop : ℝ) ≤ (centralShortPrefixUpper stop : ℝ) := by
  have exactCount : ((Finset.Icc 0 stop).filter Nat.Prime).card = (centralShortPrimes stop).length := by
    rw [← centralShortPrimes_toFinset lower upper,
      List.toFinset_card_of_nodup (centralShortPrimes_nodup stop)]
  have exactSum : (∑ p ∈ (Finset.Icc 0 stop).filter Nat.Prime, scaledWeight p) =
      ((centralShortPrimes stop).map scaledWeight).sum := by
    rw [← centralShortPrimes_toFinset lower upper, List.sum_toFinset _ (centralShortPrimes_nodup stop)]
  unfold centralShortLower centralShortPrefixUpper
  simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Rat.cast_ofNat]
  exact shortReciprocalPrefix_bounds_of_scaled_sum exactCount exactSum

theorem centralShortPrefix_le_upper {stop : ℕ} (lower : 2 ≤ stop) (upper : stop ≤ 24588) :
    shortReciprocalPrefix (stop : ℝ) ≤ (centralShortPrefixUpper stop : ℝ) :=
  (centralShortPrefix_bounds lower upper).2

private def centralShortLog (stop : ℕ) : Bound (log (stop : ℝ)) :=
  (Directed.roundAt (Directed.logRational (stop : ℚ)) 12).transport (by simp)

private def centralShortCellCheck (index : ℕ) : Bool :=
  let left := centralShortEndpoint index
  let logarithm := centralShortLog (centralShortEndpoint (index + 1))
  let loglog := Directed.roundAt (Directed.logRational logarithm.hi) 12
  decide (3 ≤ left ∧ left ≤ 24588 ∧ logarithm.valid = true ∧ loglog.valid = true ∧
    loglog.hi + 0.26157 < centralShortLower (left - 1))

section

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem centralShortBlock0 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 0 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock1 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 1 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock2 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 2 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock3 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 3 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock4 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 4 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock5 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 5 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock6 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 6 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock7 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 7 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock8 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 8 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock9 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 9 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock10 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 10 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock11 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 11 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock12 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 12 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock13 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 13 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock14 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 14 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock15 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 15 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock16 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 16 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock17 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 17 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock18 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 18 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock19 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 19 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock20 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 20 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock21 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 21 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock22 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 22 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock23 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 23 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock24 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 24 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock25 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 25 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock26 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 26 + index.val) = true := by
  decide +kernel

private theorem centralShortBlock27 :
    ∀ index : Fin 8, centralShortCellCheck (8 * 27 + index.val) = true := by
  decide +kernel

end

private theorem centralShortBlocks (block : Fin 28) :
    ∀ index : Fin 8, centralShortCellCheck (8 * block.val + index.val) = true := by
  fin_cases block
  · exact centralShortBlock0
  · exact centralShortBlock1
  · exact centralShortBlock2
  · exact centralShortBlock3
  · exact centralShortBlock4
  · exact centralShortBlock5
  · exact centralShortBlock6
  · exact centralShortBlock7
  · exact centralShortBlock8
  · exact centralShortBlock9
  · exact centralShortBlock10
  · exact centralShortBlock11
  · exact centralShortBlock12
  · exact centralShortBlock13
  · exact centralShortBlock14
  · exact centralShortBlock15
  · exact centralShortBlock16
  · exact centralShortBlock17
  · exact centralShortBlock18
  · exact centralShortBlock19
  · exact centralShortBlock20
  · exact centralShortBlock21
  · exact centralShortBlock22
  · exact centralShortBlock23
  · exact centralShortBlock24
  · exact centralShortBlock25
  · exact centralShortBlock26
  · exact centralShortBlock27

private theorem centralShortCells_checked (index : Fin 224) :
    centralShortCellCheck index.val = true := by
  have blockBound : index.val / 8 < 28 := by
    have below := index.isLt
    omega
  have checked := centralShortBlocks ⟨index.val / 8, blockBound⟩
    ⟨index.val % 8, Nat.mod_lt _ (by decide)⟩
  change centralShortCellCheck (8 * (index.val / 8) + index.val % 8) = true at checked
  have reconstruction : 8 * (index.val / 8) + index.val % 8 = index.val :=
    (Nat.add_comm _ _).trans (Nat.mod_add_div index.val 8)
  rwa [reconstruction] at checked

private theorem centralShortPrefix_le_before {left : ℕ} {x : ℝ}
    (leftPositive : 0 < left) (fromLeft : (left : ℝ) ≤ x) :
    shortReciprocalPrefix ((left - 1 : ℕ) : ℝ) ≤ shortReciprocalPrefixBefore x := by
  unfold shortReciprocalPrefix shortReciprocalPrefixBefore
  rw [Nat.floor_natCast]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨interval, prime⟩ := Finset.mem_filter.mp hp
    have pLt : p < left := by
      have := (Finset.mem_Icc.mp interval).2
      omega
    have pBelow : (p : ℝ) < x := (Nat.cast_lt.mpr pLt).trans_le fromLeft
    have ceilBound : p < ⌈x⌉₊ := lt_of_not_ge (fun h => not_le_of_gt pBelow (Nat.ceil_le.mp h))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr ceilBound, prime⟩
  · intro p _ _
    positivity

private theorem centralShortCell_sound {index : ℕ} (indexBound : index < 224) {x : ℝ}
    (fromLeft : (centralShortEndpoint index : ℝ) ≤ x)
    (toRight : x ≤ (centralShortEndpoint (index + 1) : ℝ)) :
    log (log x) + 0.26157 < shortReciprocalPrefixBefore x := by
  have check := centralShortCells_checked ⟨index, indexBound⟩
  unfold centralShortCellCheck at check
  obtain ⟨leftLower, leftUpper, logValid, loglogValid, strict⟩ := of_decide_eq_true check
  change 3 ≤ centralShortEndpoint index at leftLower
  change centralShortEndpoint index ≤ 24588 at leftUpper
  have xLarge : 1 < x := (show (1 : ℝ) < centralShortEndpoint index by exact_mod_cast
    (show 1 < centralShortEndpoint index by omega)).trans_le fromLeft
  have logXToRight := (Real.log_le_log (by linarith : 0 < x) toRight).trans
    ((centralShortLog (centralShortEndpoint (index + 1))).sound logValid).2
  have loglogUpper := (Real.log_le_log (Real.log_pos xLarge) logXToRight).trans
    ((Directed.roundAt (Directed.logRational (centralShortLog (centralShortEndpoint
      (index + 1))).hi) 12).sound loglogValid).2
  have numeric := (Rat.cast_lt (K := ℝ)).mpr strict
  push_cast at numeric
  norm_num at numeric
  have finiteLower := (centralShortPrefix_bounds
    (show 2 ≤ centralShortEndpoint index - 1 by omega)
    (show centralShortEndpoint index - 1 ≤ 24588 by omega)).1
  norm_num at ⊢
  exact (((add_le_add loglogUpper le_rfl).trans_lt numeric).trans_le finiteLower).trans_le
    (centralShortPrefix_le_before (by omega) fromLeft)

private theorem centralShortCells_cover {x : ℝ} (fromStart : (centralShortEndpoint 0 : ℝ) ≤ x)
    (count : ℕ) (toEnd : x ≤ (centralShortEndpoint (count + 1) : ℝ)) :
    ∃ index < count + 1, (centralShortEndpoint index : ℝ) ≤ x ∧
      x ≤ (centralShortEndpoint (index + 1) : ℝ) := by
  induction count with
  | zero => exact ⟨0, by decide, fromStart, toEnd⟩
  | succ count ih =>
    by_cases toPrevious : x ≤ (centralShortEndpoint (count + 1) : ℝ)
    · obtain ⟨index, bound, fromLeft, toRight⟩ := ih toPrevious
      exact ⟨index, by omega, fromLeft, toRight⟩
    · exact ⟨count + 1, by omega, (lt_of_not_ge toPrevious).le, toEnd⟩

/-- The strict-left reciprocal prefix stays above the continuous comparison
on the full prime range corresponding to the R009 short ramp for 90 ≤ log N ≤ 108. -/
theorem centralShortPrefixBefore_positive {x : ℝ} (lower : 4559 ≤ x) (upper : x ≤ 24588) :
    log (log x) + 0.26157 < shortReciprocalPrefixBefore x := by
  have start : centralShortEndpoint 0 = 4559 := by decide +kernel
  have stop : centralShortEndpoint 224 = 24588 := by decide +kernel
  have fromStart : (centralShortEndpoint 0 : ℝ) ≤ x := by
    simpa only [start, Nat.cast_ofNat] using lower
  have toEnd : x ≤ (centralShortEndpoint (223 + 1) : ℝ) := by
    change x ≤ (centralShortEndpoint 224 : ℝ)
    simpa only [stop, Nat.cast_ofNat] using upper
  obtain ⟨index, bound, fromLeft, toRight⟩ := centralShortCells_cover fromStart 223 toEnd
  exact centralShortCell_sound bound fromLeft toRight

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem centralShortExponent_directed :
    (4559 : ℝ) < exp ((337 / 3600 : ℝ) * 90) ∧ exp ((337 / 3600 : ℝ) * 108) < 24588 := by
  let lower := Directed.expRational ((337 / 3600 : ℚ) * 90)
  let upper := Directed.expRational ((337 / 3600 : ℚ) * 108)
  have lowerValid : lower.valid = true := by decide +kernel
  have upperValid : upper.valid = true := by decide +kernel
  have lowerChecked : (4559 : ℚ) < lower.lo := by decide +kernel
  have upperChecked : upper.hi < (24588 : ℚ) := by decide +kernel
  have left := ((Rat.cast_lt (K := ℝ)).mpr lowerChecked).trans_le (lower.sound lowerValid).1
  have right := (upper.sound upperValid).2.trans_lt ((Rat.cast_lt (K := ℝ)).mpr upperChecked)
  norm_num [lower, upper] at left right ⊢
  exact ⟨left, right⟩

theorem centralShortGate_log_lower {length : ℝ} (lower : 90 ≤ length) :
    log (4559 : ℝ) ≤ (337 / 3600 : ℝ) * length := by
  have cutoffLower := centralShortExponent_directed.1.le.trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left lower (by norm_num)))
  exact (log_le_iff_le_exp (by norm_num)).2 cutoffLower

#print axioms centralShortPrefixBefore_positive
#print axioms centralShortGate_log_lower

end
end ChenSections.SectionFour
