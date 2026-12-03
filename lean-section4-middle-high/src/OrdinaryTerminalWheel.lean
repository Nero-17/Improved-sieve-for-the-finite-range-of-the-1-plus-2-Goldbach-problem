import OrdinaryTerminalRestore

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

private def tailWheel : Finset ℕ := (range 210).filter (fun r => r.Coprime 210)

private theorem tailWheel_card : tailWheel.card = 48 := by decide +kernel

private theorem coprime_remainder_210 {n : ℕ} (coprime : n.Coprime 210) :
    n % 210 ∈ tailWheel := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
  change (n % 210).gcd 210 = 1
  rw [← Nat.gcd_rec 210 n, Nat.gcd_comm]
  exact coprime

private theorem coprime_210_of_sifted {N n : ℕ}
    (shortCutoff : (7 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)))
    (member : n ∈ siftedPrimeInputs N) : (N - n).Coprime 210 := by
  obtain ⟨_, _, _, atLeastTwo, sifted⟩ := mem_filter.mp member
  have notDvd {p : ℕ} (prime : p.Prime) (small : p ≤ 7) : ¬p ∣ N - n := by
    intro divides
    have pMember := Nat.mem_primeFactors.mpr ⟨prime, divides, by omega⟩
    have below : (p : ℝ) ≤ (7 : ℝ) := by exact_mod_cast small
    exact (not_lt_of_ge (below.trans shortCutoff)) (sifted p pMember)
  have one {p : ℕ} (prime : p.Prime) (small : p ≤ 7) : (N - n).Coprime p :=
    (prime.coprime_iff_not_dvd.mpr (notDvd prime small)).symm
  rw [show (210 : ℕ) = 2 * (3 * (5 * 7)) by decide, Nat.coprime_mul_iff_right,
    Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  exact ⟨one (by decide) (by decide), one (by decide) (by decide),
    one (by decide) (by decide), one (by decide) (by decide)⟩

private theorem quadraticPrimeWeight_le_terminalLog {N n : ℕ}
    (member : n ∈ siftedPrimeInputs N) :
    quadraticPrimeWeight N n ≤ log (N : ℝ) / 4 := by
  obtain ⟨inRange, prime, _, _, _⟩ := mem_filter.mp member
  have below := mem_range.mp inRange
  have logBound := log_le_log (Nat.cast_pos.mpr prime.pos) (show (n : ℝ) ≤ N by exact_mod_cast below.le)
  have profile : (n : ℝ) / N * (1 - (n : ℝ) / N) ≤ 1 / 4 := by
    nlinarith only [sq_nonneg ((n : ℝ) / N - 1 / 2)]
  unfold quadraticPrimeWeight
  rw [mul_assoc]
  exact ((mul_le_mul_of_nonneg_left profile (log_nonneg (by exact_mod_cast prime.one_le))).trans
    (mul_le_mul_of_nonneg_right logBound (by norm_num))).trans_eq (by ring)

/-- Keep only complementary multiples whose remaining factor is coprime to
210. Each of the 48 residue classes contributes at most one endpoint. -/
theorem actualSquareProgression_le_wheel {N q : ℕ}
    (shortCutoff : (7 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ))) (qPositive : 0 < q)
    (logNonnegative : 0 ≤ log (N : ℝ)) :
    actualSquareProgression N q ≤
      (log (N : ℝ) / 4) * (48 * ((N : ℝ) / (210 * (q : ℝ)^2) + 1)) := by
  let support := (siftedPrimeInputs N).filter (fun n => q * q ∣ N - n)
  let quotient (n : ℕ) := (N - n) / (q * q)
  let code (n : ℕ) := (quotient n / 210, quotient n % 210)
  let last := N / (q * q) / 210
  let space := range (last + 1) ×ˢ tailWheel
  have codeOn (n : ℕ) (member : n ∈ support) :
      quotient n * (q * q) = N - n :=
    Nat.div_mul_cancel (mem_filter.mp member).2
  have inclusion : support.image code ⊆ space := by
    rintro pair h
    obtain ⟨n, member, rfl⟩ := mem_image.mp h
    have quotientBound : quotient n / 210 ≤ last := by
      exact Nat.div_le_div_right (Nat.div_le_div_right (Nat.sub_le N n))
    have positive := coprime_210_of_sifted shortCutoff (mem_filter.mp member).1
    have divides : quotient n ∣ N - n := ⟨q * q, (codeOn n member).symm⟩
    have coprime := positive.coprime_dvd_left divides
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le quotientBound), coprime_remainder_210 coprime⟩
  have injective : Set.InjOn code ↑support := by
    intro n nMember m mMember same
    have first := congrArg Prod.fst same
    have second := congrArg Prod.snd same
    have firstIdentity := Nat.mod_add_div (quotient n) 210
    have secondIdentity := Nat.mod_add_div (quotient m) 210
    dsimp only [code] at first second
    have quotientEqual : quotient n = quotient m := by omega
    have complements := codeOn n nMember
    rw [quotientEqual, codeOn m mMember] at complements
    have nBelow := mem_range.mp (mem_filter.mp (mem_filter.mp nMember).1).1
    have mBelow := mem_range.mp (mem_filter.mp (mem_filter.mp mMember).1).1
    omega
  have count : support.card ≤ (last + 1) * 48 := by
    have rel := card_le_card inclusion
    rw [card_image_of_injOn injective] at rel
    simpa [space, tailWheel_card] using rel
  have combined : last * (210 * (q * q)) ≤ N := by
    have step := Nat.div_mul_le_self (N / (q * q)) 210
    have following := Nat.div_mul_le_self N (q * q)
    change last * 210 ≤ N / (q * q) at step
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right (q * q) step).trans following
  have lastBound : (last : ℝ) ≤ (N : ℝ) / (210 * (q : ℝ)^2) := by
    have denPositive : (0 : ℝ) < 210 * (q : ℝ)^2 := by positivity
    apply (le_div_iff₀ denPositive).mpr
    exact_mod_cast (show last * (210 * q ^ 2) ≤ N by simpa [pow_two] using combined)
  have massBound : (support.card : ℝ) ≤ 48 * ((N : ℝ) / (210 * (q : ℝ)^2) + 1) := by
    have countR : (support.card : ℝ) ≤ ((last : ℝ) + 1) * 48 := by exact_mod_cast count
    linarith only [countR, lastBound]
  change (∑ n ∈ support, quadraticPrimeWeight N n) ≤ _
  calc
    _ ≤ ∑ _n ∈ support, log (N : ℝ) / 4 :=
      sum_le_sum fun n member => quadraticPrimeWeight_le_terminalLog (mem_filter.mp member).1
    _ = (log (N : ℝ) / 4) * support.card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left massBound (div_nonneg logNonnegative (by norm_num))

private theorem inverseSquare_step {wheel floor p : ℕ} (wheelPositive : 0 < wheel)
    (floorPositive : 0 < floor) (blockLower : floor + 1 ≤ p / wheel) :
    1 / (p : ℝ)^2 ≤ (1 / (wheel : ℝ)^2) *
      (1 / ((p / wheel - (floor + 1) : ℕ) + (floor : ℝ)) -
        1 / ((p / wheel - (floor + 1) : ℕ) + (floor : ℝ) + 1)) := by
  let block := p / wheel
  have lower : (wheel : ℝ) * block ≤ (p : ℝ) := by
    exact_mod_cast (by simpa [block, Nat.mul_comm] using (Nat.div_mul_le_self p wheel) :
      wheel * block ≤ p)
  have blockLowerR : (floor : ℝ) + 1 ≤ block := by exact_mod_cast blockLower
  have floorReal : (0 : ℝ) < floor := by exact_mod_cast floorPositive
  have wheelR : (0 : ℝ) < wheel := by exact_mod_cast wheelPositive
  have blockR : (1 : ℝ) < block := by linarith
  have castSub : ((block - (floor + 1) : ℕ) : ℝ) = (block : ℝ) - ((floor : ℝ) + 1) := by
    rw [Nat.cast_sub blockLower, Nat.cast_add, Nat.cast_one]
  change _ ≤ (1 / (wheel : ℝ)^2) *
    (1 / (((block - (floor + 1) : ℕ) : ℝ) + (floor : ℝ)) -
      1 / (((block - (floor + 1) : ℕ) : ℝ) + (floor : ℝ) + 1))
  rw [castSub]
  have inverseIdentity :
    (1 / (wheel : ℝ)^2) *
      (1 / ((block : ℝ) - ((floor : ℝ) + 1) + floor) -
        1 / ((block : ℝ) - ((floor : ℝ) + 1) + floor + 1)) =
      1 / ((wheel : ℝ)^2 * ((block : ℝ) - 1) * block) := by
    rw [show (block : ℝ) - ((floor : ℝ) + 1) + floor = (block : ℝ) - 1 by ring,
      show (block : ℝ) - 1 + 1 = (block : ℝ) by ring]
    field_simp [show (block : ℝ) ≠ 0 by linarith, show (block : ℝ) - 1 ≠ 0 by linarith, wheelR.ne'] <;> ring
  rw [inverseIdentity]
  have bPos : 0 < (block : ℝ) - 1 := by linarith
  have denominatorPos : 0 < (wheel : ℝ)^2 * ((block : ℝ) - 1) * block := by
    exact mul_pos (mul_pos (sq_pos_of_pos wheelR) bPos) (by linarith)
  apply one_div_le_one_div_of_le denominatorPos
  calc
    _ ≤ (wheel : ℝ)^2 * (block : ℝ) * block := by
      gcongr
      linarith
    _ = ((wheel : ℝ) * block)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) lower 2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- Any long prime tail can be priced using only the permitted classes
modulo 210 and a telescoping rational direction. -/
theorem terminalWheelInverseSquare_le (primes : Finset ℕ) {floor : ℕ} (floorPositive : 0 < floor)
    (blockLower : ∀ p ∈ primes, floor + 1 ≤ p / 210)
    (coprime : ∀ p ∈ primes, p.Coprime 210) :
    (∑ p ∈ primes, (1 : ℝ) / (p : ℝ)^2) ≤ 48 / (210^2 * (floor : ℝ)) := by
  let code (p : ℕ) := (p / 210 - (floor + 1), p % 210)
  let last := primes.sup id
  let space := range (last + 1) ×ˢ tailWheel
  let telescoping (slot : ℕ) : ℝ :=
    (1 / 210^2 : ℝ) * (1 / ((slot : ℝ) + floor) - 1 / ((slot : ℝ) + floor + 1))
  have inclusion : primes.image code ⊆ space := by
    rintro pair h
    obtain ⟨p, member, rfl⟩ := mem_image.mp h
    have pBelow : p ≤ last := le_sup (f := id) member
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp [code]; omega), coprime_remainder_210 (coprime p member)⟩
  have injective : Set.InjOn code ↑primes := by
    intro p hp q hq same
    have first := congrArg Prod.fst same
    have second := congrArg Prod.snd same
    have pLower := blockLower p hp
    have qLower := blockLower q hq
    dsimp only [code] at first second
    omega
  have nonnegative (slot : ℕ) : 0 ≤ telescoping slot := by
    have denominator : 0 < (slot : ℝ) + floor := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by exact_mod_cast floorPositive)
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (one_div_le_one_div_of_le denominator (by linarith)))
  have telescope :
      (∑ slot ∈ range (last + 1), telescoping slot) ≤ (1 : ℝ) / (210^2 * (floor : ℝ)) := by
    unfold telescoping
    rw [← mul_sum]
    let f (slot : ℕ) : ℝ := 1 / ((slot : ℝ) + floor)
    have equality := congrArg Neg.neg (Finset.sum_range_sub f (last + 1))
    have sumIdentity :
        (∑ slot ∈ range (last + 1),
          (1 / ((slot : ℝ) + floor) - 1 / ((slot : ℝ) + floor + 1))) =
          1 / (floor : ℝ) - 1 / (((last + 1 : ℕ) : ℝ) + floor) := by
      simpa [f, ← Finset.sum_neg_distrib, neg_sub, Nat.cast_succ, Nat.cast_zero,
        add_assoc, add_left_comm, add_comm] using equality
    rw [sumIdentity]
    have rightNonnegative : (0 : ℝ) ≤ 1 / ((((last + 1 : ℕ) : ℝ)) + floor) :=
      div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    calc
      _ ≤ (1 / 210^2 : ℝ) * (1 / (floor : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (sub_le_self _ rightNonnegative) (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ ∑ p ∈ primes, telescoping (code p).1 := by
      apply sum_le_sum
      intro p member
      exact inverseSquare_step (by decide : 0 < 210) floorPositive (blockLower p member)
    _ = ∑ pair ∈ primes.image code, telescoping pair.1 := by rw [sum_image injective]
    _ ≤ ∑ pair ∈ space, telescoping pair.1 :=
      sum_le_sum_of_subset_of_nonneg inclusion (fun pair _ _ => nonnegative pair.1)
    _ ≤ _ := by
      unfold space
      rw [Finset.sum_product]
      simp only [Finset.sum_const, tailWheel_card, nsmul_eq_mul, Nat.cast_ofNat]
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left telescope (by norm_num : (0 : ℝ) ≤ 48)).trans_eq (by ring)

#print axioms actualSquareProgression_le_wheel
#print axioms terminalWheelInverseSquare_le

end
end UnifiedSievePilot
