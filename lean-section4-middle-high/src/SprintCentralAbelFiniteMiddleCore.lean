import SprintCentralAbelFiniteBase
import SprintCentralAbelFiniteMiddleData

namespace ChenSections.SectionFour.UpperShortMiddleCertificate

open Finset Real ChenSections.LowerRowProof
open ShortReciprocalCertificate

set_option maxRecDepth 16000

noncomputable section

def middleShortBlockStart (block : ℕ) : ℕ := 2 + 8192 * block

private def middleShortBlockOf (stop : ℕ) : ℕ := (stop - 2) / 8192

private theorem middleShortBlockOf_bounds {stop : ℕ} (lower : 2 ≤ stop) (upper : stop ≤ 592900) :
    middleShortBlockOf stop < 73 ∧ middleShortBlockStart (middleShortBlockOf stop) ≤ stop ∧
      stop ≤ middleShortBlockStart (middleShortBlockOf stop) + 8192 := by
  unfold middleShortBlockOf middleShortBlockStart
  omega

private theorem middleShortBlockStart_succ (block : ℕ) :
    middleShortBlockStart (block + 1) = middleShortBlockStart block + 8192 := by
  unfold middleShortBlockStart
  omega

private theorem middleShortBlock_covered {block : ℕ} (bound : block < 73) :
    middleShortBlockStart block + 8192 ≤ PsiFinite.baseCover := by
  have range : middleShortBlockStart block + 8192 ≤ 600000 := by
    unfold middleShortBlockStart
    omega
  exact range.trans (by decide)

def middleShortBlockSum (block : ℕ) : ℕ :=
  bitmapSum 12 (middleShortBlockStart block + 1) (middleShortBitmap block)

private theorem intervalSum_eq_maskedBitmap {first stop : ℕ} (firstOdd : first % 2 = 1)
    (firstLower : 3 ≤ first) (startBefore : first - 1 ≤ stop) (stopBound : stop ≤ first - 1 + 8192)
    (covered : first - 1 + 8192 ≤ PsiFinite.baseCover) :
    intervalSum (first - 1) stop = bitmapSum 12 first
      (segmentBitmap first 12 &&& (2 ^ ((stop - (first - 1) + 1) / 2) - 1)) := by
  have testBit {index : ℕ} (inside : index < 2 ^ 12) :
      (segmentBitmap first 12 &&& (2 ^ ((stop - (first - 1) + 1) / 2) - 1)).testBit index = true ↔
        (first + 2 * index).Prime ∧ first + 2 * index ≤ stop := by
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
      segmentBitmap_testBit firstOdd firstLower (by simpa using covered)]
    simp only [inside, true_and, decide_eq_true_eq]
    exact and_congr_right fun _ => by omega
  rw [bitmapSum_eq]
  calc
    _ = ∑ index ∈ range (2 ^ 12),
        if (first + 2 * index).Prime ∧ first + 2 * index ≤ stop then scaledWeight (first + 2 * index) else 0 := by
      unfold intervalSum
      rw [← sum_filter]
      symm
      refine sum_bij (fun index _ => first + 2 * index) ?_ ?_ ?_ ?_
      · intro index member
        obtain ⟨_, prime, below⟩ := mem_filter.mp member
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, below⟩, prime⟩
      · intro i _ j _ equal
        omega
      · intro prime member
        obtain ⟨interval, primality⟩ := mem_filter.mp member
        obtain ⟨above, below⟩ := mem_Ioc.mp interval
        rcases primality.eq_two_or_odd with two | odd
        · omega
        · have same : first + 2 * ((prime - first) / 2) = prime := by omega
          refine ⟨(prime - first) / 2, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, same⟩
          simpa only [same] using And.intro primality below
      · intro index _
        rfl
    _ = _ := by
      apply sum_congr rfl
      intro index member
      have spec := testBit (mem_range.mp member)
      by_cases included : (first + 2 * index).Prime ∧ first + 2 * index ≤ stop
      · rw [ite_eq_left included, ite_eq_left (spec.mpr included)]
      · have absent : ¬(segmentBitmap first 12 &&& (2 ^ ((stop - (first - 1) + 1) / 2) - 1)).testBit index = true :=
          fun present => included (spec.mp present)
        rw [ite_eq_right included, ite_eq_right absent]

private theorem middleShortBlock_interval_eq {block : ℕ} (bound : block < 73)
    (bitmap : segmentBitmap (middleShortBlockStart block + 1) 12 = middleShortBitmap block) :
    intervalSum (middleShortBlockStart block) (middleShortBlockStart (block + 1)) = middleShortBlockSum block := by
  have odd : (middleShortBlockStart block + 1) % 2 = 1 := by unfold middleShortBlockStart; omega
  have lower : 3 ≤ middleShortBlockStart block + 1 := by unfold middleShortBlockStart; omega
  have covered : middleShortBlockStart block + 1 - 1 + 2 * 2 ^ 12 ≤ PsiFinite.baseCover := by
    simpa using middleShortBlock_covered bound
  simpa [middleShortBlockSum, middleShortBlockStart_succ] using
    intervalSum_eq_of_bitmap odd lower covered bitmap (rfl : middleShortBlockSum block = middleShortBlockSum block)

private theorem middleShortCumulative_correct
    (verifiedBitmap : ∀ block : Fin 73,
      segmentBitmap (middleShortBlockStart block.val + 1) 12 = middleShortBitmap block.val)
    (verifiedCumulative : ∀ block : Fin 73, middleShortCumulative (block.val + 1) =
      middleShortCumulative block.val + middleShortBlockSum block.val) :
    ∀ block ≤ 73, intervalSum 2 (middleShortBlockStart block) = middleShortCumulative block := by
  intro block
  induction block with
  | zero =>
      intro _
      have starts : middleShortBlockStart 0 = 2 := rfl
      have total : middleShortCumulative 0 = 0 := rfl
      rw [starts, total]
      simp [intervalSum]
  | succ block preceding =>
      intro bound
      have valid : block < 73 := by omega
      have start : 2 ≤ middleShortBlockStart block := by unfold middleShortBlockStart; omega
      have ordered : middleShortBlockStart block ≤ middleShortBlockStart (block + 1) := by
        rw [middleShortBlockStart_succ]
        omega
      rw [intervalSum_add start ordered, preceding (by omega),
        middleShortBlock_interval_eq valid (verifiedBitmap ⟨block, valid⟩)]
      exact (verifiedCumulative ⟨block, valid⟩).symm

private def middleShortPrefixTicks (stop : ℕ) : ℕ :=
  let block := middleShortBlockOf stop
  let start := middleShortBlockStart block
  let taken := (stop - start + 1) / 2
  500000000000000 + middleShortCumulative block +
    bitmapSum 12 (start + 1) (middleShortBitmap block &&& ((1 <<< taken) - 1))

private theorem middleShortPrefixTicks_correct
    (verifiedBitmap : ∀ block : Fin 73,
      segmentBitmap (middleShortBlockStart block.val + 1) 12 = middleShortBitmap block.val)
    (verifiedCumulative : ∀ block : Fin 73, middleShortCumulative (block.val + 1) =
      middleShortCumulative block.val + middleShortBlockSum block.val)
    {stop : ℕ} (lower : 2 ≤ stop) (upper : stop ≤ 592900) :
    (∑ prime ∈ (Icc 0 stop).filter Nat.Prime, scaledWeight prime) = middleShortPrefixTicks stop := by
  obtain ⟨valid, startBefore, stopBound⟩ := middleShortBlockOf_bounds lower upper
  let block := middleShortBlockOf stop
  let start := middleShortBlockStart block
  have initial : 2 ≤ start := by dsimp [start, middleShortBlockStart]; omega
  have odd : (start + 1) % 2 = 1 := by dsimp [start, middleShortBlockStart]; omega
  have nontrivial : 3 ≤ start + 1 := by omega
  have covered : start + 1 - 1 + 8192 ≤ PsiFinite.baseCover := by
    simpa [start, block] using middleShortBlock_covered valid
  have partialSum := intervalSum_eq_maskedBitmap odd nontrivial
    (show start + 1 - 1 ≤ stop by simpa using startBefore)
    (show stop ≤ start + 1 - 1 + 8192 by simpa using stopBound) covered
  rw [verifiedBitmap ⟨block, valid⟩, Nat.add_sub_cancel] at partialSum
  have full := middleShortCumulative_correct verifiedBitmap verifiedCumulative block valid.le
  have prefixSum := prefixSum_eq lower
  change (∑ prime ∈ (Icc 0 stop).filter Nat.Prime, scaledWeight prime) = _ at prefixSum
  rw [prefixSum, intervalSum_add initial startBefore, full, partialSum]
  simp only [middleShortPrefixTicks, start, block, Nat.one_shiftLeft, Nat.add_assoc]

private def middleShortPrefixLower (stop : ℕ) : ℚ :=
  ((middleShortPrefixTicks stop : ℚ) - ((stop + 1 : ℕ) : ℚ)) / 1000000000000000

private theorem middleShortPrefixLower_le
    (verifiedBitmap : ∀ block : Fin 73,
      segmentBitmap (middleShortBlockStart block.val + 1) 12 = middleShortBitmap block.val)
    (verifiedCumulative : ∀ block : Fin 73, middleShortCumulative (block.val + 1) =
      middleShortCumulative block.val + middleShortBlockSum block.val)
    {stop : ℕ} (lower : 2 ≤ stop) (upper : stop ≤ 592900) :
    (middleShortPrefixLower stop : ℝ) ≤ shortReciprocalPrefix (stop : ℝ) := by
  have ticks := middleShortPrefixTicks_correct verifiedBitmap verifiedCumulative lower upper
  have actual := (shortReciprocalPrefix_bounds_of_scaled_sum (stop := stop) rfl ticks).1
  have cardBound : ((Icc 0 stop).filter Nat.Prime).card ≤ stop + 1 := by
    calc
      _ ≤ (Icc 0 stop).card := card_le_card (filter_subset _ _)
      _ = _ := by simp [Nat.card_Icc]
  have countReal : (((Icc 0 stop).filter Nat.Prime).card : ℝ) ≤ (stop : ℝ) + 1 := by exact_mod_cast cardBound
  unfold middleShortPrefixLower
  push_cast
  exact (div_le_div_of_nonneg_right (by linarith only [countReal]) (by norm_num)).trans actual

private theorem shortReciprocalPrefix_le_before {left : ℕ} {x : ℝ}
    (leftPositive : 0 < left) (fromLeft : (left : ℝ) ≤ x) :
    shortReciprocalPrefix ((left - 1 : ℕ) : ℝ) ≤ shortReciprocalPrefixBefore x := by
  unfold shortReciprocalPrefix shortReciprocalPrefixBefore
  rw [Nat.floor_natCast]
  apply sum_le_sum_of_subset_of_nonneg
  · intro prime member
    obtain ⟨interval, isPrime⟩ := mem_filter.mp member
    have primeBelow : prime < left := by have := (mem_Icc.mp interval).2; omega
    have castBelow : (prime : ℝ) < x := (Nat.cast_lt.mpr primeBelow).trans_le fromLeft
    have belowCeil : prime < ⌈x⌉₊ := lt_of_not_ge (fun above => (not_le_of_gt castBelow) (Nat.ceil_le.mp above))
    exact mem_filter.mpr ⟨mem_Iio.mpr belowCeil, isPrime⟩
  · intro prime _ _
    positivity

private def middleShortLog (stop : ℕ) : Bound (log (stop : ℝ)) :=
  (Directed.roundAt (Directed.logRational (stop : ℚ)) 12).transport (by simp)

def middleShortCellCheck (index : ℕ) : Bool :=
  let left := middleShortEndpoint index
  let logarithm := middleShortLog (middleShortEndpoint (index + 1))
  let loglog := Directed.roundAt (Directed.logRational logarithm.hi) 12
  decide (3 ≤ left ∧ left - 1 ≤ 592900 ∧ logarithm.valid = true ∧ loglog.valid = true ∧
    loglog.hi + 0.26132 ≤ middleShortPrefixLower (left - 1))

private theorem middleShortCell_sound
    (verifiedBitmap : ∀ block : Fin 73,
      segmentBitmap (middleShortBlockStart block.val + 1) 12 = middleShortBitmap block.val)
    (verifiedCumulative : ∀ block : Fin 73, middleShortCumulative (block.val + 1) =
      middleShortCumulative block.val + middleShortBlockSum block.val)
    {index : ℕ} (checked : middleShortCellCheck index = true) {x : ℝ}
    (fromLeft : (middleShortEndpoint index : ℝ) ≤ x)
    (toRight : x ≤ (middleShortEndpoint (index + 1) : ℝ)) :
    -(0.00025 : ℝ) ≤ shortReciprocalPrefixBefore x - log (log x) - 0.26157 := by
  unfold middleShortCellCheck at checked
  obtain ⟨leftLower, leftUpper, logValid, loglogValid, comparison⟩ := of_decide_eq_true checked
  have xLarge : 1 < x := (show (1 : ℝ) < middleShortEndpoint index by
    exact_mod_cast (show 1 < middleShortEndpoint index by omega)).trans_le fromLeft
  have logXToRight := (log_le_log (by linarith only [xLarge] : 0 < x) toRight).trans
    ((middleShortLog (middleShortEndpoint (index + 1))).sound logValid).2
  have upperLogLog := (log_le_log (log_pos xLarge) logXToRight).trans
    ((Directed.roundAt (Directed.logRational (middleShortLog (middleShortEndpoint
      (index + 1))).hi) 12).sound loglogValid).2
  have arithmetic := (Rat.cast_le (K := ℝ)).mpr comparison
  push_cast at arithmetic
  have prefixLower := middleShortPrefixLower_le verifiedBitmap verifiedCumulative (by omega) leftUpper
  have included := shortReciprocalPrefix_le_before (by omega) fromLeft
  linarith only [upperLogLog, arithmetic, prefixLower, included]

private theorem middleShortCell_cover {x : ℝ} (fromStart : (middleShortEndpoint 0 : ℝ) ≤ x) :
    ∀ count, x ≤ (middleShortEndpoint (count + 1) : ℝ) →
      ∃ index ≤ count, (middleShortEndpoint index : ℝ) ≤ x ∧ x ≤ (middleShortEndpoint (index + 1) : ℝ) := by
  intro count
  induction count with
  | zero =>
      intro toFinish
      exact ⟨0, le_rfl, fromStart, toFinish⟩
  | succ count previous =>
      intro toFinish
      rcases le_or_gt x (middleShortEndpoint (count + 1) : ℝ) with before | after
      · obtain ⟨index, bound, lower, upper⟩ := previous before
        exact ⟨index, bound.trans (Nat.le_succ count), lower, upper⟩
      · exact ⟨count + 1, le_rfl, after.le, toFinish⟩

theorem middleShortPrefixBefore_defect_ge_of_checks
    (verifiedBitmap : ∀ block : Fin 73,
      segmentBitmap (middleShortBlockStart block.val + 1) 12 = middleShortBitmap block.val)
    (verifiedCumulative : ∀ block : Fin 73, middleShortCumulative (block.val + 1) =
      middleShortCumulative block.val + middleShortBlockSum block.val)
    (verifiedCells : ∀ index : Fin 671, middleShortCellCheck index.val = true)
    {x : ℝ} (lower : 24587 ≤ x) (upper : x ≤ 592900) :
    -(0.00025 : ℝ) ≤ shortReciprocalPrefixBefore x - log (log x) - 0.26157 := by
  have starts : middleShortEndpoint 0 = 24587 := rfl
  have finishes : middleShortEndpoint 671 = 592900 := rfl
  have fromStart : (middleShortEndpoint 0 : ℝ) ≤ x := by simpa only [starts, Nat.cast_ofNat] using lower
  have toFinish : x ≤ (middleShortEndpoint (670 + 1) : ℝ) := by
    change x ≤ (middleShortEndpoint 671 : ℝ)
    simpa only [finishes, Nat.cast_ofNat] using upper
  obtain ⟨index, bound, fromLeft, toRight⟩ := middleShortCell_cover fromStart 670 toFinish
  exact middleShortCell_sound verifiedBitmap verifiedCumulative
    (verifiedCells ⟨index, by omega⟩) fromLeft toRight

#print axioms middleShortPrefixBefore_defect_ge_of_checks

end

end ChenSections.SectionFour.UpperShortMiddleCertificate
