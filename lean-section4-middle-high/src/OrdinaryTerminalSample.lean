import OrdinaryTerminalHead
import OrdinaryTerminalTail

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

/-- Analytic input for the small square columns. A uniform progression
estimate at these actual odd unit levels is enough. -/
def ordinaryPilotResidueError (N : ℕ) : Prop :=
  ∀ modulus : ℕ, Odd modulus → modulus.Coprime N → modulus ≤ 11400^2 * 1155 →
    |terminalRawProgression N modulus - ((N : ℝ) / 6) / (modulus.totient : ℝ)| ≤ 8 * sqrt (N : ℝ)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem ordinaryPilot_squareCutoff_upper {length : ℝ} (right : length ≤ 4667 / 100) :
    exp (length / 5) < (11400 : ℝ) := by
  have directed := (ordinaryRationalExp_sound (argument := (4667 : ℚ) / 500)
    (scale := 16) (terms := 16) (by norm_num) (by norm_num) (by decide) (by decide)).2
  have check : (ordinaryRationalExp (4667 / 500) 16 16).2 < 11400 := by decide +kernel
  have a := directed.trans_lt ((Rat.cast_lt (K := ℝ)).mpr check)
  norm_num at a
  exact (exp_le_exp.mpr (by linarith only [right] : length / 5 ≤ 4667 / 500)).trans_lt a

private theorem smallSquarePrime_mod6 {p : ℕ} (prime : p.Prime) (large : 77 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have no2 : ¬2 ∣ p := fun d => by
    have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) prime).mp d
    omega
  have no3 : ¬3 ∣ p := fun d => by
    have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) prime).mp d
    omega
  omega

private theorem smallSquareCard_le (s : Finset ℕ) (length : ℕ)
    (bound : ∀ p ∈ s, p < length * 6)
    (after : ∀ p ∈ s, 77 < p) (prime : ∀ p ∈ s, p.Prime) : s.card ≤ length * 2 := by
  let position (p : ℕ) := (p / 6, p % 6)
  let space := range length ×ˢ ({1, 5} : Finset ℕ)
  have inclusion : s.image position ⊆ space := by
    rintro pair member
    obtain ⟨p, inSet, rfl⟩ := mem_image.mp member
    have pBound := bound p inSet
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp [position]; omega),
      by simpa [position] using smallSquarePrime_mod6 (prime p inSet) (after p inSet)⟩
  have inj : Set.InjOn position ↑s := by
    intro p hp q hq equal
    have one := congrArg Prod.fst equal
    have two := congrArg Prod.snd equal
    dsimp only [position] at one two
    omega
  have sized := card_le_card inclusion
  rw [card_image_of_injOn inj] at sized
  have checked : space.card = length * 2 := by
    dsimp [space]
    rw [card_product, card_range]
    rw [show ({1, 5} : Finset ℕ).card = 2 by decide]
  rwa [checked] at sized

private theorem ordinaryPilot_smallSquareIndices_card {N : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100) :
    (ordinarySmallSquareIndices N).card ≤ 3800 := by
  apply smallSquareCard_le (ordinarySmallSquareIndices N) 1900
  · intro q member
    have realBound := (mem_filter.mp member).2.trans_lt (ordinaryPilot_squareCutoff_upper right)
    exact_mod_cast (show (q : ℝ) < 11400 from realBound)
  · intro q member
    exact_mod_cast (ordinaryPilot_primeCutoff left right).1.trans_lt
      (mem_filter.mp (mem_filter.mp member).1).2.2
  · intro q member
    exact (mem_filter.mp (mem_filter.mp member).1).2.1

private theorem pilotSqrt_upper {N : ℕ} (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) :
    sqrt (N : ℝ) ≤ (N : ℝ) / 12080000000 := by
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [left]
  have NPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthPositive)
  have positive : (0 : ℝ) < N := Nat.cast_pos.mpr NPositive
  have powHalf : sqrt (N : ℝ) = exp (log (N : ℝ) / 2) := by
    rw [← log_sqrt positive.le, exp_log (sqrt_pos.mpr positive)]
  have identity : sqrt (N : ℝ) = (N : ℝ) * exp (-log (N : ℝ) / 2) := by
    rw [powHalf]
    calc
      _ = exp (log (N : ℝ) + -(log (N : ℝ)) / 2) := by congr 1; ring
      _ = _ := by rw [exp_add, exp_log positive]
  rw [identity]
  exact (mul_le_mul_of_nonneg_left (ordinaryPilot_squareThresholds left).2.2 positive.le).trans_eq (by ring)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The physical square payment needs just the ordinary small-modulus
progression estimate. Both sums and the volume are the actual sieve. -/
theorem ordinaryPilot_squareDeduction_le_from_residues {N : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (progressions : ordinaryPilotResidueError N) :
    actualOrdinarySquareDeduction N ≤ 0.0039 * sieveScale N := by
  let small := ordinarySmallSquareIndices N
  let large := ordinaryLargeSquareIndices N
  let charge := centralOrdinaryComplementSquare (log (N : ℝ))
  let coefficient := ((N : ℝ) / 6) * terminalSquareHeadVolume N
  have lengthNonnegative : 0 ≤ log (N : ℝ) := by linarith only [left]
  have z := (ordinaryPilot_primeCutoff left right).1
  have headBelow := (show (11 : ℝ) ≤ 77 by norm_num).trans z
  have pPrime (p : ℕ) (member : p ∈ small) : p.Prime :=
    (mem_filter.mp (mem_filter.mp member).1).2.1
  have beyond (p : ℕ) (member : p ∈ small) : 77 < p := by
    exact_mod_cast z.trans_lt (mem_filter.mp (mem_filter.mp member).1).2.2
  have columns (q : ℕ) (member : q ∈ small) :
      actualSquareProgression N q ≤ coefficient * (1 / ((q : ℝ) * ((q : ℝ) - 1))) +
        128 * sqrt (N : ℝ) := by
    have prime := pPrime q member
    have qLarge : 11 < q := (by decide : 11 ≤ 77).trans_lt (beyond q member)
    apply terminalSquareColumn_le_from_residues prime qLarge headBelow
    intro notDvd subset sMember
    have belowQ : q < 11400 := by
      exact_mod_cast ((mem_filter.mp member).2.trans_lt (ordinaryPilot_squareCutoff_upper right))
    apply progressions _ (terminalActiveHead_subset_odd prime qLarge subset sMember)
      (terminalActiveHead_subset_coprime prime notDvd subset sMember)
    exact (terminalActiveHead_subset_modulus_le subset sMember).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul belowQ.le belowQ.le))
  have smallMain := terminalPrimeSquareReciprocal_le small pPrime beyond
  have coefficientNonnegative : 0 ≤ coefficient := by
    apply mul_nonneg (by positivity)
    unfold terminalSquareHeadVolume
    apply prod_nonneg
    intro q member
    have qLarge : (2 : ℝ) < q := by exact_mod_cast (mem_filter.mp (mem_filter.mp member).1).2.2.1
    change 0 ≤ 1 - 1 / ((q : ℝ) - 1)
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have halfCharge (q : ℕ) (member : q ∈ small) : charge q = 1 / 2 := by
    exact ite_eq_left ((mem_filter.mp member).2.trans
      (exp_le_exp.mpr (by linarith only [lengthNonnegative] :
        log (N : ℝ) / 5 ≤ (31 / 96) * log (N : ℝ))))
  have weightedSmall :
      (∑ q ∈ small, charge q * actualSquareProgression N q) ≤
        coefficient * (0.00243 / 2) + ((small.card : ℝ) * 64) * sqrt (N : ℝ) := by
    have main := mul_le_mul_of_nonneg_left smallMain coefficientNonnegative
    have rel := sum_le_sum (s := small) columns
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at rel
    have scale := div_le_div_of_nonneg_right (rel.trans (add_le_add main le_rfl)) (by norm_num : (0 : ℝ) ≤ 2)
    have physical :
        (∑ q ∈ small, charge q * actualSquareProgression N q) =
          (∑ q ∈ small, actualSquareProgression N q) / 2 := by
      rw [sum_div]
      exact sum_congr rfl (fun q member => by rw [halfCharge q member]; ring)
    rw [physical]
    convert scale using 1 <;> ring
  have headFee := mul_le_mul_of_nonneg_right (ordinaryPilot_squareHeadScale_le left right)
    (show (0 : ℝ) ≤ 0.00243 / 2 by norm_num)
  have count : (small.card : ℝ) ≤ 3800 := by exact_mod_cast ordinaryPilot_smallSquareIndices_card left right
  have columnFee : ((small.card : ℝ) * 64) * sqrt (N : ℝ) ≤ 0.00074 * sieveScale N := by
    have normalized := mul_le_mul_of_nonneg_left (ordinaryPilot_volume_lower left right)
      (show (0 : ℝ) ≤ 0.00074 by norm_num)
    calc
      _ ≤ (3800 * 64) * ((N : ℝ) / 12080000000) :=
        mul_le_mul (mul_le_mul_of_nonneg_right count (by norm_num)) (pilotSqrt_upper left) (by positivity) (by norm_num)
      _ ≤ 0.00074 * (((N : ℝ) / 6) * 0.16468) := by
        have coefficient := mul_le_mul_of_nonneg_right
          (show (3800 * 64 : ℝ) / 12080000000 ≤ 0.00074 * (0.16468 / 6) by norm_num)
          (Nat.cast_nonneg (α := ℝ) N)
        linarith only [coefficient]
      _ ≤ _ := normalized
  have feeSmall : (∑ q ∈ small, charge q * actualSquareProgression N q) ≤
      (0.002076 + 0.00074) * sieveScale N := by
    have product := add_le_add headFee columnFee
    have price := mul_le_mul_of_nonneg_right (show ((9 / 32 : ℝ) / 0.16468) * (0.00243 / 2) ≤ 0.002076 by norm_num)
      ((ordinaryPilot_volume_lower left right).trans' (by positivity))
    have exactPrice := weightedSmall.trans product
    linarith only [exactPrice, price]
  have prices := add_le_add feeSmall (ordinaryPilot_actualLargeSquareTail_le left right)
  have total : (0.002076 + 0.00074) * sieveScale N + 0.00108 * sieveScale N ≤
      0.0039 * sieveScale N := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num : (0.002076 + 0.00074 + 0.00108 : ℝ) ≤ 0.0039)
      ((ordinaryPilot_volume_lower left right).trans' (by positivity))
  rw [actualOrdinarySquareDeduction_eq_progressions]
  rw [← sum_filter_add_sum_filter_not (actualSquareIndices N)
    (fun q : ℕ => (q : ℝ) ≤ exp (log (N : ℝ) / 5))]
  exact prices.trans total

theorem ordinaryPilot_score_from_pruned {N : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (progressions : ordinaryPilotResidueError N) (bases : Finset ℕ)
    (prime : ∀ p ∈ bases, p.Prime) (small : (bases.card : ℝ) ≤ sqrt (N : ℝ)) :
    ordinaryPrunedMangoldtScore N bases - 0.0039003 * sieveScale N ≤ actualOrdinaryScore N := by
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [left]
  have restored := actualOrdinaryScore_ge_prunedMangoldt lengthPositive bases prime
  have restoration := ordinaryDirectRestorationBudget_le left right bases small
  have squares := ordinaryPilot_squareDeduction_le_from_residues left right progressions
  linarith only [restored, restoration, squares]

/-- Explicit combined allowance for composition with independently
verified root and marked-column bounds. -/
theorem ordinaryPilot_terminalCharges_le_from_residues {N : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (progressions : ordinaryPilotResidueError N) (bases : Finset ℕ)
    (small : (bases.card : ℝ) ≤ sqrt (N : ℝ)) :
    (((N.sqrt : ℝ) + 1) * (log (N : ℝ) / 4) +
        6 * ((bases.card : ℝ) * (log (N : ℝ) / 4))) +
      actualOrdinarySquareDeduction N ≤ 0.0039003 * sieveScale N := by
  have restoration := ordinaryDirectRestorationBudget_le left right bases small
  have squares := ordinaryPilot_squareDeduction_le_from_residues left right progressions
  linarith only [restoration, squares]

#print axioms ordinaryPilot_squareDeduction_le_from_residues
#print axioms ordinaryPilot_score_from_pruned
#print axioms ordinaryPilot_terminalCharges_le_from_residues

end
end UnifiedSievePilot
