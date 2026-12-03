import OrdinaryTerminalBudget
import OrdinaryTerminalWheel

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

private theorem largePrime_coprime210 {p : ℕ} (prime : p.Prime) (large : 210 < p) :
    p.Coprime 210 :=
  prime.coprime_iff_not_dvd.mpr (fun d => (not_le_of_gt large) (Nat.le_of_dvd (by decide) d))

private theorem terminalNaturalRoot_le_realRoot (N : ℕ) : (N.sqrt : ℝ) ≤ sqrt (N : ℝ) := by
  apply Real.le_sqrt_of_sq_le
  rw [pow_two]
  exact_mod_cast (Nat.le_sqrt.mp (le_refl N.sqrt))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- Actual large-prime squares are bounded by two elementary mod-210
counts, with no assumption on the distribution of primes. -/
theorem ordinaryPilot_actualLargeSquareTail_le {N : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100) :
    (∑ q ∈ ordinaryLargeSquareIndices N,
      centralOrdinaryComplementSquare (log (N : ℝ)) q * actualSquareProgression N q) ≤
      0.00108 * sieveScale N := by
  let length := log (N : ℝ)
  let primes := ordinaryLargeSquareIndices N
  let far := primes.filter (fun q : ℕ => ¬(q : ℝ) ≤ exp ((31 / 96) * length))
  let charge := centralOrdinaryComplementSquare length
  have lengthPositive : 0 < length := by dsimp [length]; linarith only [left]
  have boundLength : length ≤ 46.67 := by dsimp [length]; linarith only [right]
  have NPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num [length] at lengthPositive)
  have NRPositive : (0 : ℝ) < N := Nat.cast_pos.mpr NPositive
  obtain ⟨shortSquare, longSquare, sqrtInverse⟩ := ordinaryPilot_squareThresholds left
  have z := (ordinaryPilot_primeCutoff left right).1
  have head : (7 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)) := (by norm_num : (7 : ℝ) ≤ 77).trans z
  have prime (q : ℕ) (member : q ∈ primes) : q.Prime :=
    (mem_filter.mp (mem_filter.mp member).1).2.1
  have squareIndexLower (q : ℕ) (member : q ∈ primes) : 10785 < q := by
    have above := shortSquare.trans_lt (lt_of_not_ge (mem_filter.mp member).2)
    exact_mod_cast above
  have farIndexLower (q : ℕ) (member : q ∈ far) : 3246000 < q := by
    have above := longSquare.trans_lt (lt_of_not_ge (mem_filter.mp member).2)
    exact_mod_cast above
  have allMass := terminalWheelInverseSquare_le primes (floor := 50) (by decide)
    (fun q member => by have := squareIndexLower q member; omega)
    (fun q member => largePrime_coprime210 (prime q member) (by have := squareIndexLower q member; omega))
  have farMass := terminalWheelInverseSquare_le far (floor := 15456) (by decide)
    (fun q member => by have := farIndexLower q member; omega)
    (fun q member => largePrime_coprime210 (prime q (mem_filter.mp member).1)
      (by have := farIndexLower q member; omega))
  have weightedIdentity :
      (∑ q ∈ primes, charge q * (1 / (q : ℝ)^2)) =
        (∑ q ∈ primes, (1 : ℝ) / (q : ℝ)^2) / 2 + (∑ q ∈ far, (1 : ℝ) / (q : ℝ)^2) / 2 := by
    rw [sum_div, sum_div, show far = primes.filter _ by rfl, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    unfold charge centralOrdinaryComplementSquare
    by_cases lower : (q : ℝ) ≤ exp ((31 / 96) * length) <;> simp [lower] <;> ring
  have weightedMass :
      (∑ q ∈ primes, charge q * (1 / (q : ℝ)^2)) ≤ 0.00001093 := by
    rw [weightedIdentity]
    exact (add_le_add (div_le_div_of_nonneg_right allMass (by norm_num))
      (div_le_div_of_nonneg_right farMass (by norm_num))).trans (by norm_num)
  have chargeBounds (q : ℕ) : 0 ≤ charge q ∧ charge q ≤ 1 := by
    unfold charge centralOrdinaryComplementSquare
    split <;> norm_num
  have count : (primes.card : ℝ) ≤ (N.sqrt : ℝ) + 1 := by
    have support : primes ⊆ range (N.sqrt + 1) :=
      (filter_subset _ _).trans (filter_subset _ _)
    exact_mod_cast (show primes.card ≤ N.sqrt + 1 by simpa using card_le_card support)
  have sqrtOne : (1 : ℝ) ≤ sqrt (N : ℝ) := by
    simpa only [sqrt_one] using sqrt_le_sqrt (Nat.one_le_cast.mpr NPositive)
  have squareRoot : (N : ℝ) * exp (-length / 2) = sqrt (N : ℝ) := by
    have exponent : sqrt (N : ℝ) = exp (length / 2) := by
      dsimp [length]
      rw [← log_sqrt NRPositive.le, exp_log (sqrt_pos.mpr NRPositive)]
    have sumExponent : length + -length / 2 = length / 2 := by ring
    change (N : ℝ) * exp (-length / 2) = _
    calc
      _ = exp (length + -length / 2) := by
        rw [exp_add]
        dsimp [length]
        rw [exp_log NRPositive]
      _ = _ := by rw [sumExponent, ← exponent]
  have rootBound : sqrt (N : ℝ) ≤ (N : ℝ) * (1 / 12080000000) := by
    rw [← squareRoot]
    exact mul_le_mul_of_nonneg_left sqrtInverse NRPositive.le
  have totalWeights :
      (∑ q ∈ primes, charge q) ≤ (N : ℝ) * (2 / 12080000000) := by
    calc
      _ ≤ (primes.card : ℝ) := (sum_le_sum (fun q _ => (chargeBounds q).2)).trans_eq (by simp)
      _ ≤ _ := count
      _ ≤ 2 * sqrt (N : ℝ) := by linarith only [terminalNaturalRoot_le_realRoot N, sqrtOne]
      _ ≤ _ := (mul_le_mul_of_nonneg_left rootBound (show (0 : ℝ) ≤ 2 by norm_num)).trans_eq (by ring)
  have input :
      (∑ q ∈ primes, charge q * actualSquareProgression N q) ≤
        (length / 4 * 48) *
          (((N : ℝ) / 210) * (∑ q ∈ primes, charge q * (1 / (q : ℝ)^2)) +
            ∑ q ∈ primes, charge q) := by
    calc
      _ ≤ ∑ q ∈ primes, charge q * ((length / 4) * (48 * ((N : ℝ) / (210 * (q : ℝ)^2) + 1))) :=
        sum_le_sum fun q member => mul_le_mul_of_nonneg_left
          (actualSquareProgression_le_wheel head (prime q member).pos lengthPositive.le)
          (chargeBounds q).1
      _ = _ := by
        rw [mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro q _
        ring
  have numerator := add_le_add (mul_le_mul_of_nonneg_left weightedMass
      (div_nonneg (Nat.cast_nonneg N) (by norm_num : (0 : ℝ) ≤ 210))) totalWeights
  have normalized := mul_le_mul_of_nonneg_left (ordinaryPilot_volume_lower left right)
    (show (0 : ℝ) ≤ 0.00108 by norm_num)
  calc
    _ ≤ _ := input
    _ ≤ (length / 4 * 48) * (((N : ℝ) / 210) * 0.00001093 + (N : ℝ) * (2 / 12080000000)) :=
      mul_le_mul_of_nonneg_left numerator (by positivity)
    _ ≤ (46.67 / 4 * 48) * (((N : ℝ) / 210) * 0.00001093 + (N : ℝ) * (2 / 12080000000)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right boundLength (by norm_num)) (by norm_num))
        (by positivity)
    _ ≤ 0.00108 * (((N : ℝ) / 6) * 0.16468) := by
      have coeff : (46.67 / 4 * 48 : ℝ) * ((1 / 210) * 0.00001093 + 2 / 12080000000) ≤
          0.00108 * (1 / 6 * 0.16468) := by norm_num
      nlinarith only [mul_le_mul_of_nonneg_left coeff (Nat.cast_nonneg (α := ℝ) N)]
    _ ≤ _ := normalized

#print axioms ordinaryPilot_actualLargeSquareTail_le

end
end UnifiedSievePilot
