import SprintTailBase
import OrdinaryTerminalWheel

namespace UnifiedSievePilot

open Finset Real

noncomputable section

private theorem sprintTailBase_expOne : (5 / 2 : ℝ) ≤ exp 1 := by
  have series := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at series ⊢
  exact_mod_cast series

private theorem sprintTailBase_expLower {x : ℝ} (anchor : 26 ≤ x) :
    (20000000000 : ℝ) ≤ exp x := by
  calc
    _ ≤ (5 / 2 : ℝ)^26 := by norm_num
    _ ≤ (exp 1)^26 := pow_le_pow_left₀ (by norm_num) sprintTailBase_expOne 26
    _ = exp 26 := by rw [← exp_nat_mul]; norm_num
    _ ≤ _ := exp_le_exp.mpr anchor

private theorem sprintTailBase_expDecay {length : ℝ} (lengthLower : 280 ≤ length) :
    length ^ 2 / exp ((3 / 32) * length) ≤ 0.000004 := by
  have u : 0 ≤ length / 280 := by linarith only [lengthLower]
  have linear : length / 280 ≤ exp (length / 280 - 1) :=
    by linarith only [add_one_le_exp (length / 280 - 1)]
  have quadratic := pow_le_pow_left₀ u linear 2
  rw [div_pow, ← exp_nat_mul] at quadratic
  have anchor : (20000000000 : ℝ) ≤ exp ((3 / 32) * 280) := sprintTailBase_expLower (by norm_num)
  have growth : exp (2 * (length / 280 - 1)) ≤ exp ((3 / 32) * (length - 280)) :=
    exp_le_exp.mpr (by linarith only [lengthLower])
  have ratio : length ^ 2 / (280 : ℝ)^2 ≤ exp ((3 / 32) * length) / exp ((3 / 32) * 280) := by
    rw [← exp_sub, ← mul_sub]
    exact quadratic.trans growth
  have crossed := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 280^2) (exp_pos _)).mp ratio
  have lower := mul_le_mul_of_nonneg_left anchor (sq_nonneg length)
  apply (div_le_iff₀ (exp_pos _)).mpr
  nlinarith only [crossed, lower, (exp_pos ((3 / 32) * length)).le]

private theorem sprintTailBase_squareMass {gate : ℝ} (gateLower : 840 ≤ gate)
    (primes : Finset ℕ) (isPrime : ∀ q ∈ primes, Nat.Prime q)
    (large : ∀ q ∈ primes, gate < (q : ℝ)) :
    (∑ q ∈ primes, (1 : ℝ) / (q : ℝ)^2) ≤ 1 / gate := by
  let floor : ℕ := ⌊gate / 420⌋₊
  have floorUpper : (floor : ℝ) ≤ gate / 420 := Nat.floor_le (by linarith only [gateLower])
  have floorLower : gate / 840 ≤ (floor : ℝ) := by
    have next : gate / 420 < (floor : ℝ) + 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (gate / 420)
    linarith only [gateLower, next]
  have floorPositive : 0 < floor := Nat.cast_pos.mp (show (0 : ℝ) < floor by linarith only [gateLower, floorLower])
  have block : ∀ q ∈ primes, floor + 1 ≤ q / 210 := by
    intro q member
    apply (Nat.le_div_iff_mul_le (by decide : (0 : ℕ) < 210)).mpr
    have order : ((floor : ℝ) + 1) * 210 ≤ q := by linarith only [gateLower, floorUpper, large q member]
    exact_mod_cast order
  have coprime : ∀ q ∈ primes, q.Coprime 210 := by
    intro q member
    apply (isPrime q member).coprime_iff_not_dvd.mpr
    intro divisor
    have bounded := Nat.le_of_dvd (by decide : (0 : ℕ) < 210) divisor
    have realBound : (q : ℝ) ≤ 210 := by exact_mod_cast bounded
    linarith only [gateLower, large q member, realBound]
  apply (terminalWheelInverseSquare_le primes floorPositive block coprime).trans
  apply (div_le_div_iff₀ (by positivity) (by linarith only [gateLower])).mpr
  linarith only [gateLower, floorLower]

/-- Terminal price for the actual square progressions and restoration chains
on the upper interval. The only analytic premise is the sieve volume lower bound. -/
theorem sprintTailBase_restoration_le {N : ℕ} (bases : Finset ℕ) (basesCard : bases.card ≤ 512)
    (lengthLower : 280 ≤ log (N : ℝ))
    (volumeLower : ((N : ℝ) / 6) * (0.70 / ((3 / 32) * log (N : ℝ))) ≤ sieveScale N) :
    sprintTailOrdinaryRestoration N bases ≤ 0.000010 * sieveScale N := by
  let length : ℝ := log (N : ℝ)
  let gate := exp ((3 / 32) * length)
  let marks := actualSquareIndices N
  have positive : 0 < length := by linarith only [lengthLower]
  have NPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num [length] at positive)
  have castNPositive : (0 : ℝ) < N := Nat.cast_pos.mpr NPositive
  have gatePositive : 0 < gate := exp_pos _
  have gateLarge : 840 ≤ gate := (by norm_num : (840 : ℝ) ≤ 20000000000).trans
    (sprintTailBase_expLower (by change 26 ≤ (3 / 32 : ℝ) * length; linarith only [lengthLower]))
  have sqrtExp : sqrt (N : ℝ) = exp (length / 2) := by
    dsimp [length]
    rw [← log_sqrt castNPositive.le, exp_log (sqrt_pos.mpr castNPositive)]
  have sqrtNat : (N.sqrt : ℝ) ≤ sqrt (N : ℝ) := by
    apply le_sqrt_of_sq_le
    rw [pow_two]
    exact_mod_cast (Nat.le_sqrt.mp (le_refl N.sqrt))
  have sqrtLarge : (20000000000 : ℝ) ≤ sqrt (N : ℝ) := by
    rw [sqrtExp]
    exact sprintTailBase_expLower (by linarith only [lengthLower])
  have sqrtSmall : sqrt (N : ℝ) ≤ ((N : ℝ) / gate) / 20000000000 := by
    have gapPrice : (20000000000 : ℝ) ≤ exp ((1 / 2 - 3 / 32) * length) :=
      sprintTailBase_expLower (by linarith only [lengthLower])
    have reduced := (le_div_iff₀ (by norm_num : (0 : ℝ) < 20000000000)).mpr
      (mul_le_mul_of_nonneg_left gapPrice (sqrt_nonneg (N : ℝ)))
    calc
      _ ≤ _ := reduced
      _ = _ := by
        congr 1
        rw [sqrtExp, ← exp_add]
        change exp _ = (N : ℝ) / exp ((3 / 32) * length)
        rw [← exp_log castNPositive, ← exp_sub]
        congr 1
        dsimp only [length]
        ring
  have isPrime (q : ℕ) (member : q ∈ marks) : q.Prime := (mem_filter.mp member).2.1
  have beyond (q : ℕ) (member : q ∈ marks) : gate < (q : ℝ) := (mem_filter.mp member).2.2
  have squareMass := sprintTailBase_squareMass gateLarge marks isPrime beyond
  have markCard : (marks.card : ℝ) ≤ (N.sqrt : ℝ) + 1 := by
    have count : marks.card ≤ N.sqrt + 1 := by
      have subset : marks ⊆ range (N.sqrt + 1) := by
        intro q member
        exact (mem_filter.mp member).1
      simpa using card_le_card subset
    exact_mod_cast count
  have squareEstimate : actualOrdinarySquareDeduction N ≤
      (length / 4) * (48 * (((N : ℝ) / 210) * (1 / gate) + (marks.card : ℝ))) := by
    rw [actualOrdinarySquareDeduction_eq_progressions]
    change (∑ q ∈ marks, _) ≤ _
    calc
      _ ≤ ∑ q ∈ marks, (length / 4) * (48 * (((N : ℝ) / 210) * (1 / (q : ℝ)^2) + 1)) := by
        apply sum_le_sum
        intro q member
        have charge : centralOrdinaryComplementSquare length q ≤ 1 := by
          unfold centralOrdinaryComplementSquare
          split <;> norm_num
        apply (mul_le_of_le_one_left (actualSquareProgression_nonneg N q) charge).trans
        have estimate := actualSquareProgression_le_wheel (N := N) (q := q)
          ((by norm_num : (7 : ℝ) ≤ 840).trans gateLarge) (isPrime q member).pos positive.le
        convert estimate using 1 <;> ring
      _ = (length / 4) * (48 * (((N : ℝ) / 210) * (∑ q ∈ marks, (1 : ℝ) / (q : ℝ)^2) + (marks.card : ℝ))) := by
        rw [← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum]
        simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add (mul_le_mul_of_nonneg_left squareMass
          (show (0 : ℝ) ≤ (N : ℝ) / 210 by positivity)) le_rfl
  have pruningCard : (bases.card : ℝ) ≤ 512 := by exact_mod_cast basesCard
  have collected : ((N.sqrt : ℝ) + 1 + 6 * (bases.card : ℝ)) + 48 * (marks.card : ℝ) ≤
      ((N : ℝ) / gate) / 100 := by
    have first : ((N.sqrt : ℝ) + 1 + 6 * (bases.card : ℝ)) + 48 * (marks.card : ℝ) ≤ 100 * sqrt (N : ℝ) :=
      by linarith only [markCard, sqrtNat, sqrtLarge, pruningCard]
    have ratioNonneg : 0 ≤ (N : ℝ) / gate := by positivity
    linarith only [first, sqrtSmall, ratioNonneg]
  have total : sprintTailOrdinaryRestoration N bases ≤ (length / 2) * ((N : ℝ) / gate) := by
    unfold sprintTailOrdinaryRestoration
    have scaled := mul_le_mul_of_nonneg_left collected (show 0 ≤ length / 4 by positivity)
    have leading : (length / 4) * (48 * (((N : ℝ) / 210) * (1 / gate))) ≤
        (length / 4) * (((N : ℝ) / gate) / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ratioNonneg : 0 ≤ (N : ℝ) / gate := by positivity
      simp only [div_eq_mul_inv, one_mul] at ratioNonneg ⊢
      nlinarith only [ratioNonneg]
    change _ ≤ _
    nlinarith only [squareEstimate, scaled, leading, mul_nonneg positive.le (show 0 ≤ (N : ℝ) / gate by positivity)]
  have scalar : (length / 2) / gate ≤ (0.000010 / 6) * (0.70 / ((3 / 32) * length)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ gatePositive (by positivity)).mpr
    have decay := (div_le_iff₀ gatePositive).mp (sprintTailBase_expDecay lengthLower)
    nlinarith only [decay, gatePositive.le]
  calc
    _ ≤ _ := total
    _ = ((length / 2) / gate) * (N : ℝ) := by ring
    _ ≤ ((0.000010 / 6) * (0.70 / ((3 / 32) * length))) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right scalar castNPositive.le
    _ = 0.000010 * (((N : ℝ) / 6) * (0.70 / ((3 / 32) * length))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left volumeLower (by norm_num)

#print axioms sprintTailBase_restoration_le

/-- Upper-range ordinary bound with the square and restoration charges
proved from the moving cutoff and a volume estimate. -/
theorem sprintTailOrdinaryBase_of_volume {N : ℕ} (bases coordinates : Finset ℕ)
    (lengthLower : 280 ≤ log (N : ℝ)) (primeBases : ∀ p ∈ bases, p.Prime)
    (basesCard : bases.card ≤ 512)
    (volumeLower : ((N : ℝ) / 6) * (0.70 / ((3 / 32) * log (N : ℝ))) ≤ sieveScale N)
    {distributionError : ℝ}
    (lowNet : (0.4065696748 - distributionError - sprintTailOrdinaryLowAbel (log (N : ℝ))) * sieveScale N ≤
      sprintTailOrdinaryLowNet N bases coordinates)
    (highMarks : ordinaryPrunedHighMarkPayment N bases ≤
      (sprintTailHighMarkPrincipal + sprintTailOrdinaryHighAbel (log (N : ℝ))) * sieveScale N) :
    (0.1992602454 - distributionError) * sieveScale N ≤ actualOrdinaryScore N := by
  apply sprintTailOrdinaryBase_of_physical_components bases coordinates lengthLower primeBases lowNet highMarks
    (sprintTailBase_restoration_le bases basesCard lengthLower volumeLower)
  have envelope := sprintTailAbel_add_restoration_le lengthLower
  have extra : 0 ≤ 0.306 * exp (-(3 / 32) * log (N : ℝ)) := by positivity
  linarith only [envelope, extra]

#print axioms sprintTailOrdinaryBase_of_volume

end

end UnifiedSievePilot
