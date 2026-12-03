import OrdinaryTerminal

namespace UnifiedSievePilot

open Finset
open scoped Classical

private def terminalTrialDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private def directedPrimeSquareReciprocal (prime : ℕ) : ℕ :=
  (10000000000 + prime * (prime - 1) - 1) / (prime * (prime - 1))

private def terminalPrimeSquareEntry (index : ℕ) : ℕ :=
  let candidate := index + 78
  if candidate ≤ 3996 ∧ terminalTrialDivisors.all (fun divisor => candidate % divisor != 0)
  then directedPrimeSquareReciprocal candidate else 0

private def terminalPrimeSquareBlock (block : ℕ) : ℕ :=
  ∑ index ∈ range 100, terminalPrimeSquareEntry (block * 100 + index)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem terminalPrimeSquareFiniteCheck :
    (∑ block ∈ range 40, terminalPrimeSquareBlock block) ≤ 23460938 := by
  have b0 : terminalPrimeSquareBlock 0 = 14554995 := by decide +kernel
  have b1 : terminalPrimeSquareBlock 1 = 3889480 := by decide +kernel
  have b2 : terminalPrimeSquareBlock 2 = 1431987 := by decide +kernel
  have b3 : terminalPrimeSquareBlock 3 = 951998 := by decide +kernel
  have b4 : terminalPrimeSquareBlock 4 = 542920 := by decide +kernel
  have b5 : terminalPrimeSquareBlock 5 = 430621 := by decide +kernel
  have b6 : terminalPrimeSquareBlock 6 = 262387 := by decide +kernel
  have b7 : terminalPrimeSquareBlock 7 = 202942 := by decide +kernel
  have b8 : terminalPrimeSquareBlock 8 = 162859 := by decide +kernel
  have b9 : terminalPrimeSquareBlock 9 = 142196 := by decide +kernel
  have b10 : terminalPrimeSquareBlock 10 = 103541 := by decide +kernel
  have b11 : terminalPrimeSquareBlock 11 = 87144 := by decide +kernel
  have b12 : terminalPrimeSquareBlock 12 = 81084 := by decide +kernel
  have b13 : terminalPrimeSquareBlock 13 = 63466 := by decide +kernel
  have b14 : terminalPrimeSquareBlock 14 = 64837 := by decide +kernel
  have b15 : terminalPrimeSquareBlock 15 = 57023 := by decide +kernel
  have b16 : terminalPrimeSquareBlock 16 = 40181 := by decide +kernel
  have b17 : terminalPrimeSquareBlock 17 = 38786 := by decide +kernel
  have b18 : terminalPrimeSquareBlock 18 = 27089 := by decide +kernel
  have b19 : terminalPrimeSquareBlock 19 = 34387 := by decide +kernel
  have b20 : terminalPrimeSquareBlock 20 = 31233 := by decide +kernel
  have b21 : terminalPrimeSquareBlock 21 = 24084 := by decide +kernel
  have b22 : terminalPrimeSquareBlock 22 = 25861 := by decide +kernel
  have b23 : terminalPrimeSquareBlock 23 = 25508 := by decide +kernel
  have b24 : terminalPrimeSquareBlock 24 = 12442 := by decide +kernel
  have b25 : terminalPrimeSquareBlock 25 = 18786 := by decide +kernel
  have b26 : terminalPrimeSquareBlock 26 = 21623 := by decide +kernel
  have b27 : terminalPrimeSquareBlock 27 = 15068 := by decide +kernel
  have b28 : terminalPrimeSquareBlock 28 = 15176 := by decide +kernel
  have b29 : terminalPrimeSquareBlock 29 = 10897 := by decide +kernel
  have b30 : terminalPrimeSquareBlock 30 = 10261 := by decide +kernel
  have b31 : terminalPrimeSquareBlock 31 = 12510 := by decide +kernel
  have b32 : terminalPrimeSquareBlock 32 = 12608 := by decide +kernel
  have b33 : terminalPrimeSquareBlock 33 = 9326 := by decide +kernel
  have b34 : terminalPrimeSquareBlock 34 = 10430 := by decide +kernel
  have b35 : terminalPrimeSquareBlock 35 = 10643 := by decide +kernel
  have b36 : terminalPrimeSquareBlock 36 = 7923 := by decide +kernel
  have b37 : terminalPrimeSquareBlock 37 = 8197 := by decide +kernel
  have b38 : terminalPrimeSquareBlock 38 = 7810 := by decide +kernel
  have b39 : terminalPrimeSquareBlock 39 = 629 := by decide +kernel
  norm_num [Finset.sum_range_succ, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39]

private theorem directedPrimeSquareReciprocal_upper {prime : ℕ} (lower : 2 ≤ prime) :
    1 / ((prime : ℝ) * ((prime : ℝ) - 1)) ≤ (directedPrimeSquareReciprocal prime : ℝ) / 10000000000 := by
  let denominator := prime * (prime - 1)
  have denominatorPos : 0 < denominator := Nat.mul_pos (by omega) (by omega)
  have realDenominator : (denominator : ℝ) = (prime : ℝ) * ((prime : ℝ) - 1) := by
    simp [denominator, Nat.cast_sub (show 1 ≤ prime by omega)]
  have rounding : 10000000000 ≤ directedPrimeSquareReciprocal prime * denominator := by
    have lower := Nat.div_mul_le_self (10000000000 + denominator - 1) denominator
    have rem := Nat.mod_lt (10000000000 + denominator - 1) denominatorPos
    have equality := Nat.mod_add_div (10000000000 + denominator - 1) denominator
    unfold directedPrimeSquareReciprocal
    change 10000000000 ≤ (10000000000 + denominator - 1) / denominator * denominator
    rw [Nat.mul_comm _ denominator]
    omega
  rw [← realDenominator]
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr denominatorPos) (by norm_num)).mpr
  exact_mod_cast rounding

private theorem prime_trial_divisors {prime : ℕ} (isPrime : prime.Prime) (above : 77 < prime) :
    terminalTrialDivisors.all (fun divisor => prime % divisor != 0) = true := by
  apply List.all_eq_true.mpr
  intro divisor member
  have listFacts : divisor.Prime ∧ divisor ≤ 61 := by
    have allFacts : ∀ d ∈ terminalTrialDivisors, d.Prime ∧ d ≤ 61 := by decide +kernel
    exact allFacts divisor member
  by_contra! bad
  have divides : divisor ∣ prime := Nat.dvd_of_mod_eq_zero (by simpa using bad)
  have equal := (Nat.prime_dvd_prime_iff_eq listFacts.1 isPrime).mp divides
  omega

private theorem terminalPrimeSquareFiniteBound (primes : Finset ℕ)
    (isPrime : ∀ p ∈ primes, p.Prime) (lower : ∀ p ∈ primes, 77 < p)
    (upper : ∀ p ∈ primes, p ≤ 3996) :
    (∑ p ∈ primes, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ (23460938 : ℝ) / 10000000000 := by
  let index (p : ℕ) := ((p - 78) / 100, (p - 78) % 100)
  let entries := (range 40) ×ˢ (range 100)
  let charge (position : ℕ × ℕ) := terminalPrimeSquareEntry (position.1 * 100 + position.2)
  have decoded (p : ℕ) : (index p).1 * 100 + (index p).2 = p - 78 := by
    dsimp only [index]
    have step := Nat.mod_add_div (p - 78) 100
    omega
  have trueEntry (p : ℕ) (member : p ∈ primes) :
      charge (index p) = directedPrimeSquareReciprocal p := by
    have original : p - 78 + 78 = p := by have := lower p member; omega
    unfold charge
    rw [decoded]
    simp [terminalPrimeSquareEntry, original, upper p member, prime_trial_divisors (isPrime p member) (lower p member)]
  have inclusion : primes.image index ⊆ entries := by
    rintro position h
    obtain ⟨p, member, rfl⟩ := mem_image.mp h
    have above := lower p member
    have below := upper p member
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp [index]; omega), mem_range.mpr (by dsimp [index]; omega)⟩
  have injective : Set.InjOn index ↑primes := by
    intro p hp q hq equal
    have lhs := decoded p
    have rhs := decoded q
    have hpLower := lower p hp
    have hqLower := lower q hq
    rw [equal] at lhs
    omega
  have integerBound :
      (∑ p ∈ primes, directedPrimeSquareReciprocal p) ≤ 23460938 := by
    calc
      _ = ∑ p ∈ primes, charge (index p) := sum_congr rfl (fun p h => (trueEntry p h).symm)
      _ = ∑ position ∈ primes.image index, charge position := (sum_image injective).symm
      _ ≤ ∑ position ∈ entries, charge position := sum_le_sum_of_subset_of_nonneg inclusion (by intros; omega)
      _ ≤ _ := by
        unfold entries charge
        rw [Finset.sum_product]
        exact terminalPrimeSquareFiniteCheck
  calc
    _ ≤ ∑ p ∈ primes, (directedPrimeSquareReciprocal p : ℝ) / 10000000000 :=
      sum_le_sum fun p h => directedPrimeSquareReciprocal_upper (by have := lower p h; omega)
    _ ≤ _ := by
      rw [← sum_div, ← Nat.cast_sum]
      exact div_le_div_of_nonneg_right (by exact_mod_cast integerBound) (by norm_num)

private theorem prime_remainder_Six {prime : ℕ} (isPrime : prime.Prime) (above : 77 < prime) :
    prime % 6 = 1 ∨ prime % 6 = 5 := by
  have no2 : ¬2 ∣ prime := fun divides => by
    have equal := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) isPrime).mp divides
    omega
  have no3 : ¬3 ∣ prime := fun divides => by
    have equal := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) isPrime).mp divides
    omega
  omega

private noncomputable def squareTailStep (slot : ℕ) : ℝ :=
  (1 / 36 : ℝ) * (1 / ((slot : ℝ) + 665) - 1 / ((slot : ℝ) + 666))

private theorem squareTailStep_nonneg (slot : ℕ) : 0 ≤ squareTailStep slot := by
  unfold squareTailStep
  have s : (0 : ℝ) ≤ slot := by positivity
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr
    (one_div_le_one_div_of_le (by linarith) (by linarith)))

private theorem terminalPrimeSquareTailPoint {p : ℕ} (large : 3996 < p) (isPrime : p.Prime) :
    1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ squareTailStep (p / 6 - 666) := by
  let block := p / 6
  have blockLower : 666 ≤ block := by dsimp [block]; omega
  have modBounds := prime_remainder_Six isPrime (by omega)
  have lower : 6 * block + 1 ≤ p := by dsimp [block]; omega
  have blockR : (666 : ℝ) ≤ block := by exact_mod_cast blockLower
  have lowerR : (6 : ℝ) * block + 1 ≤ p := by exact_mod_cast lower
  have power : 36 * ((block : ℝ) - 1) * block ≤ (p : ℝ) * ((p : ℝ) - 1) := by
    have first : (6 : ℝ) * block - 6 ≤ p := by linarith
    have second : (6 : ℝ) * block ≤ (p : ℝ) - 1 := by linarith
    have product := mul_le_mul first second (by linarith : 0 ≤ (6 : ℝ) * block)
      (show (0 : ℝ) ≤ p by positivity)
    nlinarith only [product]
  have castSub : ((block - 666 : ℕ) : ℝ) = (block : ℝ) - 666 := Nat.cast_sub blockLower
  change _ ≤ squareTailStep (block - 666)
  rw [squareTailStep, castSub]
  have identity : (1 / 36 : ℝ) * (1 / ((block : ℝ) - 666 + 665) - 1 / ((block : ℝ) - 666 + 666)) =
      1 / (36 * ((block : ℝ) - 1) * block) := by
    have nn₀ : (block : ℝ) - 666 + 665 ≠ 0 := by linarith
    have nn₁ : (block : ℝ) - 666 + 666 ≠ 0 := by linarith
    have nn₂ : (block : ℝ) - 1 ≠ 0 := by linarith
    have nn₃ : (block : ℝ) ≠ 0 := by linarith
    field_simp [nn₀, nn₁, nn₂, nn₃] <;> ring
  rw [identity]
  have leftPositive : (0 : ℝ) < (block : ℝ) - 1 := by linarith
  have blockPositive : (0 : ℝ) < block := by linarith
  exact one_div_le_one_div_of_le (mul_pos (mul_pos (by norm_num) leftPositive) blockPositive) power

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem terminalPrimeSquareTailBound (primes : Finset ℕ)
    (isPrime : ∀ p ∈ primes, p.Prime) (lower : ∀ p ∈ primes, 3996 < p) :
    (∑ p ∈ primes, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 2 / (36 * 665) := by
  let index (p : ℕ) := (p / 6 - 666, p % 6)
  let limit := primes.sup id
  let entries := (range (limit + 1)) ×ˢ ({1, 5} : Finset ℕ)
  have inclusion : primes.image index ⊆ entries := by
    rintro position h
    obtain ⟨p, member, rfl⟩ := mem_image.mp h
    have bound : p ≤ limit := le_sup (f := id) member
    have rest := prime_remainder_Six (isPrime p member) (by have := lower p member; omega)
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp [index]; omega), by simpa [index] using rest⟩
  have injective : Set.InjOn index ↑primes := by
    intro p hp q hq equal
    have first := congrArg Prod.fst equal
    have second := congrArg Prod.snd equal
    have hpLower := lower p hp
    have hqLower := lower q hq
    dsimp only [index] at first second
    omega
  have sumSteps :
      (∑ slot ∈ range (limit + 1), squareTailStep slot) ≤ (1 : ℝ) / (36 * 665) := by
    unfold squareTailStep
    rw [← mul_sum]
    have telescope : (∑ slot ∈ range (limit + 1), (1 / ((slot : ℝ) + 665) - 1 / ((slot : ℝ) + 666))) =
        (1 : ℝ) / 665 - 1 / (((limit + 1 : ℕ) : ℝ) + 665) := by
      let f : ℕ → ℝ := fun slot => 1 / ((slot : ℝ) + 665)
      have exactSum := congrArg Neg.neg (Finset.sum_range_sub f (limit + 1))
      simpa [f, ← Finset.sum_neg_distrib, neg_sub, Nat.cast_add, Nat.cast_one,
        show ∀ x : ℝ, x + 1 + 665 = x + 666 by intro x; ring] using exactSum
    rw [telescope]
    have positive : 0 ≤ (1 : ℝ) / ((((limit + 1 : ℕ) : ℝ)) + 665) :=
      div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg _) (by norm_num))
    linarith only [positive]
  calc
    _ ≤ ∑ p ∈ primes, squareTailStep (index p).1 := by
      apply sum_le_sum
      intro p member
      change 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ squareTailStep (p / 6 - 666)
      exact terminalPrimeSquareTailPoint (lower p member) (isPrime p member)
    _ = ∑ position ∈ primes.image index, squareTailStep position.1 := by rw [sum_image injective]
    _ ≤ ∑ position ∈ entries, squareTailStep position.1 :=
      sum_le_sum_of_subset_of_nonneg inclusion fun position _ _ => squareTailStep_nonneg position.1
    _ ≤ _ := by
      unfold entries
      rw [Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_insert_of_notMem (by decide : (1 : ℕ) ∉ ({5} : Finset ℕ)),
        Finset.card_singleton, nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
      rw [← mul_sum]
      linarith only [sumSteps]

/-- Certified reciprocal-square mass for every finite prime window past the
left cutoff. The proof fills the finite part by exact bounded trial division,
then telescopes only the two possible classes modulo six. -/
theorem terminalPrimeSquareReciprocal_le (primes : Finset ℕ)
    (isPrime : ∀ p ∈ primes, p.Prime) (lower : ∀ p ∈ primes, 77 < p) :
    (∑ p ∈ primes, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 0.00243 := by
  let small := primes.filter (· ≤ 3996)
  let large := primes.filter (fun p => ¬p ≤ 3996)
  have split := sum_filter_add_sum_filter_not primes (· ≤ 3996)
    (fun p : ℕ => (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))
  have finite := terminalPrimeSquareFiniteBound small
    (fun p hp => isPrime p (mem_filter.mp hp).1) (fun p hp => lower p (mem_filter.mp hp).1)
    (fun p hp => (mem_filter.mp hp).2)
  have tail := terminalPrimeSquareTailBound large
    (fun p hp => isPrime p (mem_filter.mp hp).1) (fun p hp => Nat.lt_of_not_ge (mem_filter.mp hp).2)
  change (∑ p ∈ small, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) +
    (∑ p ∈ large, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) = _ at split
  linarith only [finite, tail, split]

#print axioms terminalPrimeSquareReciprocal_le

end UnifiedSievePilot
