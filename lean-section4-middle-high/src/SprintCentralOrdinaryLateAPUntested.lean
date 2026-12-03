import SprintTailDistributionUntestedPrice
import SprintCentralOrdinarySingletonActualScalar

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable def centralLateUntestedRate (N : ℕ) : ℝ :=
  sqrt (N : ℝ) * (centralSingletonEffective * log (N : ℝ))

private theorem centralLate_rawHead_error_word [GeneralizedRiemannHypothesis] {N word : ℕ}
    (tail : 108 ≤ log (N : ℝ)) (positive : 0 < word)
    (wordCap : (word : ℝ) ≤ exp (centralSingletonEffective * log (N : ℝ))) :
    |ordinaryHeadAPError N word ordinaryPilotPruningBases| ≤ 8 * centralLateUntestedRate N := by
  let length := log (N : ℝ)
  let effective : ℝ := centralSingletonEffective
  let cap := centralLateUntestedRate N
  have tail90 : 90 ≤ length := by linarith only [tail]
  have lengthNN : 0 ≤ log (N : ℝ) := by linarith only [tail]
  have capNN : 0 ≤ cap := by unfold cap centralLateUntestedRate centralSingletonEffective; positivity
  have log105 : log (105 : ℝ) ≤ 5 := by
    have taylor := sum_le_exp_of_nonneg (x := (5 : ℝ)) (by norm_num) 8
    norm_num [sum_range_succ, Nat.factorial] at taylor
    exact (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 105)).mpr (by linarith only [taylor])
  have levelUpper : effective * length + log 105 ≤ (3 / 5) * length := by
    unfold effective centralSingletonEffective length
    linarith only [tail, log105]
  have count : ((ordinaryActiveHead N).powerset.card : ℝ) ≤ 8 := by
    have included : (ordinaryActiveHead N).powerset ⊆ ordinaryHeadPrimes.powerset :=
      powerset_mono.mpr (filter_subset _ _)
    have hc := card_le_card included
    exact_mod_cast hc.trans (show ordinaryHeadPrimes.powerset.card ≤ 8 by decide)
  unfold ordinaryHeadAPError
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ subset ∈ (ordinaryActiveHead N).powerset, cap := by
      apply sum_le_sum
      intro subset present
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have contained : subset ⊆ ordinaryHeadPrimes := (mem_powerset.mp present).trans (filter_subset _ _)
      let modulus := word * ∏ p ∈ subset, p
      have subsetPrime (p : ℕ) (hp : p ∈ subset) : 0 < p := by
        have inHead := contained hp
        norm_num [ordinaryHeadPrimes] at inHead
        omega
      have modulusPositive : 0 < modulus := Nat.mul_pos positive (prod_pos subsetPrime)
      letI : NeZero modulus := ⟨modulusPositive.ne'⟩
      have headProduct : (∏ p ∈ subset, p) ≤ 105 := by
        have dv := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) contained
        norm_num [ordinaryHeadPrimes] at dv
        exact Nat.le_of_dvd (by norm_num) dv
      have combined : (modulus : ℝ) ≤ 105 * exp (effective * length) := by
        unfold modulus
        push_cast only [Nat.cast_mul]
        have bound : ((∏ p ∈ subset, p : ℕ) : ℝ) ≤ 105 := by exact_mod_cast headProduct
        exact (mul_le_mul wordCap bound (Nat.cast_nonneg _) (exp_pos _).le).trans_eq (mul_comm _ _)
      have level : log (modulus : ℝ) ≤ effective * length + log 105 := by
        have price := log_le_log (Nat.cast_pos.mpr modulusPositive) combined
        rwa [log_mul (by norm_num) (exp_pos _).ne', log_exp, add_comm] at price
      by_cases coprime : N.Coprime modulus
      · have raw := ordinaryPrunedAPError_le_log_of_GRH (N := N) (modulus := modulus) ordinaryPilotPruningBases
          ordinaryPilotPruningBases_prime (by norm_num [ordinaryPilotPruningBases_card]) tail90 (level.trans levelUpper) coprime
        apply raw.trans
        have pole : (3 / 5 : ℝ) / (modulus.totient : ℝ) ≤ 3 / 5 := by
          have p : (1 : ℝ) ≤ (modulus.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr modulusPositive
          exact (div_le_iff₀ (zero_lt_one.trans_le p)).mpr (by linarith only [p])
        unfold cap centralLateUntestedRate
        apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
        change _ ≤ effective * length
        have rate : (40 : ℝ) ≤ effective * length := by
          unfold effective centralSingletonEffective length
          linarith only [tail]
        have simple : (50 / 193 : ℝ) * (effective * length + log 105) + 3 / 5 ≤ effective * length := by
          linarith only [rate, log105]
        exact (add_le_add (mul_le_mul_of_nonneg_left level (by norm_num)) pole).trans simple
      · have zero := ordinaryPrunedAPError_zero_of_not_coprime coprime (ordinaryPilotPruningBases : Finset ℕ)
        change |ordinaryPrunedAPError N modulus ordinaryPilotPruningBases| ≤ cap
        rw [zero, abs_zero]
        exact capNN
    _ = ((ordinaryActiveHead N).powerset.card : ℝ) * cap := by simp [nsmul_eq_mul]
    _ ≤ 8 * cap := mul_le_mul_of_nonneg_right count capNN

#print axioms centralLate_rawHead_error_word

/-- A direct progression price for the untested terms with the original
pilot pruning bases. -/
theorem centralLateUntested_price [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 108 ≤ log (N : ℝ)) :
    |tailDistributionUntested N ordinaryPilotPruningBases| ≤ centralLateUntestedRate N *
      (24 * exp ((21 / 80) * log (N : ℝ))) := by
  let length := log (N : ℝ)
  let z := exp ((3 / 32) * length)
  let d := exp ((21 / 80) * length)
  let cap := centralLateUntestedRate N
  let coordinates := ordinaryPrimePrefix ⌊z⌋₊
  let marks := ordinaryPrunedLowMarkIndices N
  have zNonneg := (exp_pos ((3 / 32) * length)).le
  have dNonneg := (exp_pos ((21 / 80) * length)).le
  have lengthNN : 0 ≤ log (N : ℝ) := by linarith only [tail]
  have capNonneg : 0 ≤ cap := by unfold cap centralLateUntestedRate centralSingletonEffective; positivity
  have zD : z ≤ d := exp_le_exp.mpr (by linarith only [lengthNN])
  have oneD : (1 : ℝ) ≤ d := one_le_exp_iff.mpr (by positivity)
  have level : d ≤ exp (centralSingletonEffective * length) := by
    apply exp_le_exp.mpr
    unfold centralSingletonEffective length
    linarith only [lengthNN]
  have coordinateFacts (p : ℕ) (member : p ∈ coordinates) : 1 ≤ p ∧ (p : ℝ) ≤ z := by
    obtain ⟨support, _, prime⟩ := mem_filter.mp member
    exact ⟨prime.one_le, (Nat.le_floor_iff zNonneg).mp (Nat.lt_succ_iff.mp (mem_range.mp support))⟩
  have markFacts (p : ℕ) (member : p ∈ marks) : 1 ≤ p ∧ (p : ℝ) ≤ d := by
    have facts := tail_distribution_lowMark_support member
    exact ⟨facts.1.one_le, facts.2.2⟩
  have coordinateCount := tail_positiveSupport_card coordinates zNonneg coordinateFacts
  have marksCount := tail_positiveSupport_card marks dNonneg markFacts
  have sumPrice (support : Finset ℕ) (facts : ∀ p ∈ support, 1 ≤ p ∧ (p : ℝ) ≤ d) :
      |∑ p ∈ support, ordinaryHeadAPError N p ordinaryPilotPruningBases| ≤ (support.card : ℝ) * (8 * cap) := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun p hp => centralLate_rawHead_error_word tail (facts p hp).1 ((facts p hp).2.trans level))
  have coordinatePrice := sumPrice coordinates (fun p hp =>
    ⟨(coordinateFacts p hp).1, (coordinateFacts p hp).2.trans zD⟩)
  have marksPrice := sumPrice marks markFacts
  have rootPrice := centralLate_rawHead_error_word (word := 1) tail (by decide) (by simpa using oneD.trans level)
  have combined : 1 + (coordinates.card : ℝ) + (marks.card : ℝ) / 2 ≤ 3 * d := by
    linarith only [coordinateCount, marksCount, oneD, zD, dNonneg]
  unfold tailDistributionUntested
  change |ordinaryHeadAPError N 1 ordinaryPilotPruningBases - (∑ p ∈ coordinates, ordinaryHeadAPError N p ordinaryPilotPruningBases) -
    (∑ p ∈ marks, ordinaryHeadAPError N p ordinaryPilotPruningBases) / 2| ≤ cap * (24 * d)
  calc
    _ ≤ |ordinaryHeadAPError N 1 ordinaryPilotPruningBases| + |∑ p ∈ coordinates, ordinaryHeadAPError N p ordinaryPilotPruningBases| +
        |∑ p ∈ marks, ordinaryHeadAPError N p ordinaryPilotPruningBases| / 2 := by
      apply (abs_sub _ _).trans
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact add_le_add (abs_sub (ordinaryHeadAPError N 1 ordinaryPilotPruningBases) (∑ p ∈ coordinates, ordinaryHeadAPError N p ordinaryPilotPruningBases)) le_rfl
    _ ≤ 8 * cap + (coordinates.card : ℝ) * (8 * cap) + (marks.card : ℝ) * (8 * cap) / 2 :=
      add_le_add (add_le_add rootPrice coordinatePrice) (div_le_div_of_nonneg_right marksPrice (by norm_num))
    _ = (1 + (coordinates.card : ℝ) + (marks.card : ℝ) / 2) * (8 * cap) := by ring
    _ ≤ (3 * d) * (8 * cap) := mul_le_mul_of_nonneg_right combined (mul_nonneg (by norm_num) capNonneg)
    _ = _ := by ring

#print axioms centralLateUntested_price

end UnifiedSievePilot

