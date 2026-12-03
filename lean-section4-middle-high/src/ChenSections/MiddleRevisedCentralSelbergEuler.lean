import ChenSections.MiddleRevisedCentralSelbergPhysical

namespace ChenSections.MiddleRevised

open Finset Real

noncomputable section

/-- The cutoff in the ordinary sieve volume paired with the switched sum. -/
def upperSwitchSelbergCutoff (length : ℝ) : ℝ := exp ((3 / 32) * length)

theorem upperSwitchSelbergCutoff_ge_seven {length : ℝ} (lengthLower : 90 ≤ length) :
    7 ≤ upperSwitchSelbergCutoff length := by
  unfold upperSwitchSelbergCutoff
  linarith only [lengthLower, add_one_le_exp ((3 / 32) * length)]

/-- Odd primes through the cutoff, including the endpoint. -/
def upperSwitchSelbergOddPrimes (cutoff : ℝ) : Finset ℕ :=
  (Icc 3 ⌊cutoff⌋₊).filter Nat.Prime

theorem mem_upperSwitchSelbergOddPrimes {p : ℕ} {cutoff : ℝ} :
    p ∈ upperSwitchSelbergOddPrimes cutoff ↔ p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ cutoff := by
  rw [upperSwitchSelbergOddPrimes, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨lower, upper⟩, prime⟩
    exact ⟨prime, lower, (Nat.le_floor_iff' prime.ne_zero).mp upper⟩
  · rintro ⟨prime, lower, upper⟩
    exact ⟨⟨lower, Nat.le_floor upper⟩, prime⟩

/-- (V_N(z)), including (V(z)) when `N = 1`. -/
def upperSwitchSelbergVolume (N : ℕ) (cutoff : ℝ) : ℝ :=
  ∏ p ∈ (upperSwitchSelbergOddPrimes cutoff).filter (fun p => ¬ p ∣ N),
    upperSwitchSelbergSurvival p

theorem upperSwitchSelbergVolume_pos (N : ℕ) (cutoff : ℝ) :
    0 < upperSwitchSelbergVolume N cutoff :=
  prod_pos fun _ member =>
    upperSwitchSelbergSurvival_pos (mem_upperSwitchSelbergOddPrimes.mp (mem_filter.mp member).1).2.1

private def selbergSmallDivisors (N : ℕ) (cutoff : ℝ) : Finset ℕ :=
  N.primeFactors.filter (fun p => 7 < p ∧ (p : ℝ) ≤ cutoff)

private def selbergLargeDivisors (N : ℕ) (cutoff : ℝ) : Finset ℕ :=
  N.primeFactors.filter (fun p => 7 < p ∧ cutoff < (p : ℝ))

/-- The remaining Euler factors from prime divisors above `z`. -/
def upperSwitchSelbergLargeCorrection (N : ℕ) (cutoff : ℝ) : ℝ :=
  ∏ p ∈ selbergLargeDivisors N cutoff, (upperSwitchSelbergSurvival p)⁻¹

theorem upperSwitchSelbergLargeCorrection_pos (N : ℕ) (cutoff : ℝ) :
    0 < upperSwitchSelbergLargeCorrection N cutoff :=
  prod_pos fun _ member => inv_pos.mpr
    (upperSwitchSelbergSurvival_pos ((by decide : 2 < 7).trans (mem_filter.mp member).2.1))

private theorem coprime_iff_prime_factors {d N : ℕ} (nonzero : N ≠ 0) :
    d.Coprime N ↔ ∀ p ∈ N.primeFactors, d.Coprime p := by
  constructor
  · intro coprime p member
    exact coprime.coprime_dvd_right (Nat.dvd_of_mem_primeFactors member)
  · intro allPrimes
    by_contra notCoprime
    obtain ⟨p, prime, dividesGcd⟩ := Nat.exists_prime_and_dvd (show d.gcd N ≠ 1 from notCoprime)
    have dividesN := dividesGcd.trans (Nat.gcd_dvd_right d N)
    have dividesD := dividesGcd.trans (Nat.gcd_dvd_left d N)
    have member := Nat.mem_primeFactors.mpr ⟨prime, dividesN, nonzero⟩
    exact (prime.coprime_iff_not_dvd.mp (allPrimes p member).symm) dividesD

private theorem selbergDenominator_eq_prime_product {N : ℕ} (nonzero : N ≠ 0) (level : ℝ) :
    upperSwitchSelbergDenominator
        (∏ p ∈ N.primeFactors.filter (7 < ·), p) level =
      upperSwitchSelbergDenominator N level := by
  apply sum_congr ?_ (fun _ _ => rfl)
  ext d
  simp only [mem_upperSwitchSelbergIndices, Nat.coprime_mul_iff_right, Nat.coprime_prod_right_iff]
  constructor
  · rintro ⟨one, upper, sf, head, tail⟩
    refine ⟨one, upper, sf, head, (coprime_iff_prime_factors nonzero).mpr ?_⟩
    intro p member
    by_cases small : p ≤ 7
    · have prime := Nat.prime_of_mem_primeFactors member
      have check : ∀ q ∈ Icc 2 7, Nat.Prime q → q ∣ 210 := by decide
      exact head.coprime_dvd_right (check p (mem_Icc.mpr ⟨prime.two_le, small⟩) prime)
    · exact tail p (mem_filter.mpr ⟨member, lt_of_not_ge small⟩)
  · rintro ⟨one, upper, sf, head, coprime⟩
    refine ⟨one, upper, sf, head, ?_⟩
    intro p member
    exact coprime.coprime_dvd_right (Nat.dvd_of_mem_primeFactors (mem_filter.mp member).1)

private theorem selbergDenominator_le_remove_factors (removed : Finset ℕ) (level : ℝ)
    (primeFacts : ∀ p ∈ removed, p.Prime ∧ 2 < p) :
    upperSwitchSelbergDenominator 1 level ≤
      (∏ p ∈ removed, (upperSwitchSelbergSurvival p)⁻¹) *
        upperSwitchSelbergDenominator (∏ p ∈ removed, p) level := by
  classical
  induction removed using Finset.induction_on with
  | empty => simp
  | @insert p rest missing inductionHypothesis =>
    have facts := primeFacts p (mem_insert_self _ _)
    have restFacts (q : ℕ) (member : q ∈ rest) := primeFacts q (mem_insert_of_mem member)
    have next := upperSwitchSelbergDenominator_le_adjoin
      (N := ∏ q ∈ rest, q) (level := level) facts.1
    have positive : 0 ≤ ∏ q ∈ rest, (upperSwitchSelbergSurvival q)⁻¹ :=
      prod_nonneg fun q member => (inv_pos.mpr (upperSwitchSelbergSurvival_pos
        (restFacts q member).2)).le
    refine (inductionHypothesis restFacts).trans ((mul_le_mul_of_nonneg_left next positive).trans_eq ?_)
    rw [prod_insert missing, prod_insert missing, upperSwitchSelbergSurvival_inv facts.2,
      mul_comm (p : ℕ) (∏ q ∈ rest, q)]
    ring

private theorem selbergVolume_cancel_small {N : ℕ} {cutoff : ℝ} (nonzero : N ≠ 0)
    (headBelow : 7 ≤ cutoff) :
    upperSwitchSelbergHeadDensity N * upperSwitchSelbergVolume 1 cutoff *
      (∏ p ∈ selbergSmallDivisors N cutoff, (upperSwitchSelbergSurvival p)⁻¹) =
        (5 / 16) * upperSwitchSelbergVolume N cutoff := by
  classical
  let tail := upperSwitchSelbergOddPrimes cutoff \ upperSwitchSelbergHeadPrimes
  have headSubset : upperSwitchSelbergHeadPrimes ⊆ upperSwitchSelbergOddPrimes cutoff := by
    intro p member
    obtain ⟨prime, lower, upper⟩ := upperSwitchSelbergHeadPrimes_facts member
    have upperCast : (p : ℝ) ≤ 7 := by exact_mod_cast upper
    exact mem_upperSwitchSelbergOddPrimes.mpr ⟨prime, lower, upperCast.trans headBelow⟩
  have headDisjoint : Disjoint upperSwitchSelbergHeadPrimes tail :=
    disjoint_left.mpr fun _ inHead inTail => (mem_sdiff.mp inTail).2 inHead
  have headAndTail : upperSwitchSelbergHeadPrimes ∪ tail = upperSwitchSelbergOddPrimes cutoff := by
    ext p
    simp only [tail, mem_union, mem_sdiff]
    constructor
    · rintro (head | ⟨member, _⟩)
      · exact headSubset head
      · exact member
    · intro member
      by_cases head : p ∈ upperSwitchSelbergHeadPrimes
      · exact Or.inl head
      · exact Or.inr ⟨member, head⟩
  have volumeAll : upperSwitchSelbergVolume 1 cutoff =
      (5 / 16) * ∏ p ∈ tail, upperSwitchSelbergSurvival p := by
    have filterAll : (upperSwitchSelbergOddPrimes cutoff).filter (fun p => ¬ p ∣ 1) =
        upperSwitchSelbergOddPrimes cutoff := by
      apply filter_true_of_mem
      exact fun p member divides =>
        (mem_upperSwitchSelbergOddPrimes.mp member).1.ne_one (Nat.dvd_one.mp divides)
    rw [upperSwitchSelbergVolume, filterAll, ← headAndTail, prod_union headDisjoint,
      upperSwitchSelbergHeadProduct]
  have volumeActual : upperSwitchSelbergVolume N cutoff =
      upperSwitchSelbergHeadDensity N * ∏ p ∈ tail.filter (fun p => ¬ p ∣ N),
        upperSwitchSelbergSurvival p := by
    unfold upperSwitchSelbergVolume upperSwitchSelbergHeadDensity
    rw [← headAndTail, filter_union, prod_union
      (headDisjoint.mono (filter_subset _ _) (filter_subset _ _))]
  have smallEq : tail.filter (· ∣ N) = selbergSmallDivisors N cutoff := by
    ext p
    simp only [tail, selbergSmallDivisors, mem_filter, mem_sdiff, mem_upperSwitchSelbergOddPrimes,
      Nat.mem_primeFactors_of_ne_zero nonzero]
    constructor
    · rintro ⟨⟨⟨prime, aboveTwo, belowCutoff⟩, noHead⟩, divides⟩
      refine ⟨⟨prime, divides⟩, ?_, belowCutoff⟩
      by_contra! belowSeven
      have check : ∀ q ∈ Icc 3 7, q.Prime → q ∈ upperSwitchSelbergHeadPrimes := by decide
      exact noHead (check p (mem_Icc.mpr ⟨aboveTwo, belowSeven⟩) prime)
    · rintro ⟨⟨prime, divides⟩, aboveSeven, belowCutoff⟩
      refine ⟨⟨⟨prime, (by decide : 2 < 7).trans aboveSeven, belowCutoff⟩, ?_⟩, divides⟩
      exact fun member => (not_le_of_gt aboveSeven) (upperSwitchSelbergHeadPrimes_facts member).2.2
  have smallPositive : 0 < ∏ p ∈ selbergSmallDivisors N cutoff, upperSwitchSelbergSurvival p :=
    prod_pos fun _ member =>
      upperSwitchSelbergSurvival_pos ((by decide : 2 < 7).trans (mem_filter.mp member).2.1)
  have cancellation :
      (∏ p ∈ tail, upperSwitchSelbergSurvival p) *
        (∏ p ∈ selbergSmallDivisors N cutoff, (upperSwitchSelbergSurvival p)⁻¹) =
          ∏ p ∈ tail.filter (fun p => ¬ p ∣ N), upperSwitchSelbergSurvival p := by
    rw [← prod_filter_mul_prod_filter_not tail (· ∣ N) upperSwitchSelbergSurvival,
      smallEq, prod_inv_distrib]
    field_simp [smallPositive.ne']
  rw [volumeAll, volumeActual, ← cancellation]
  ring

/-- Deleting primes from the Selberg sum cancels exactly once against the
ordinary sieve volume. Only prime divisors above the cutoff retain a cost. -/
theorem upperSwitchSelbergEulerRemoval {N : ℕ} {cutoff level : ℝ} (nonzero : N ≠ 0)
    (headBelow : 7 ≤ cutoff) (levelLower : 1 ≤ level) :
    upperSwitchSelbergHeadDensity N /
        (upperSwitchSelbergVolume N cutoff * upperSwitchSelbergDenominator N level) ≤
      (5 / 16) * upperSwitchSelbergLargeCorrection N cutoff /
        (upperSwitchSelbergVolume 1 cutoff * upperSwitchSelbergDenominator 1 level) := by
  classical
  have removed := selbergDenominator_le_remove_factors (N.primeFactors.filter (7 < ·)) level
    (fun p member => ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp member).1,
      (by decide : 2 < 7).trans (mem_filter.mp member).2⟩)
  rw [selbergDenominator_eq_prime_product nonzero] at removed
  have partition : N.primeFactors.filter (7 < ·) =
      selbergSmallDivisors N cutoff ∪ selbergLargeDivisors N cutoff := by
    ext p
    simp only [selbergSmallDivisors, selbergLargeDivisors, mem_filter, mem_union]
    constructor
    · intro ⟨member, aboveSeven⟩
      rcases le_or_gt (p : ℝ) cutoff with below | above
      · exact Or.inl ⟨member, aboveSeven, below⟩
      · exact Or.inr ⟨member, aboveSeven, above⟩
    · rintro (⟨member, aboveSeven, _⟩ | ⟨member, aboveSeven, _⟩) <;> exact ⟨member, aboveSeven⟩
  have disjoint : Disjoint (selbergSmallDivisors N cutoff) (selbergLargeDivisors N cutoff) :=
    disjoint_left.mpr fun _ small large =>
      (not_le_of_gt (mem_filter.mp large).2.2) (mem_filter.mp small).2.2
  rw [partition, prod_union disjoint] at removed
  change upperSwitchSelbergDenominator 1 level ≤
    ((∏ p ∈ selbergSmallDivisors N cutoff, (upperSwitchSelbergSurvival p)⁻¹) *
      upperSwitchSelbergLargeCorrection N cutoff) * upperSwitchSelbergDenominator N level at removed
  have leftPositive := mul_pos (upperSwitchSelbergVolume_pos N cutoff)
    (upperSwitchSelbergDenominator_pos (N := N) levelLower)
  have rightPositive := mul_pos (upperSwitchSelbergVolume_pos 1 cutoff)
    (upperSwitchSelbergDenominator_pos (N := 1) levelLower)
  apply (div_le_div_iff₀ leftPositive rightPositive).mpr
  calc
    _ ≤ upperSwitchSelbergHeadDensity N *
      (upperSwitchSelbergVolume 1 cutoff *
        (((∏ p ∈ selbergSmallDivisors N cutoff, (upperSwitchSelbergSurvival p)⁻¹) *
          upperSwitchSelbergLargeCorrection N cutoff) * upperSwitchSelbergDenominator N level)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left removed
        (upperSwitchSelbergVolume_pos 1 cutoff).le) (upperSwitchSelbergHeadDensity_pos N).le
    _ = (upperSwitchSelbergHeadDensity N * upperSwitchSelbergVolume 1 cutoff *
        (∏ p ∈ selbergSmallDivisors N cutoff, (upperSwitchSelbergSurvival p)⁻¹)) *
        (upperSwitchSelbergLargeCorrection N cutoff * upperSwitchSelbergDenominator N level) := by ring
    _ = _ := by rw [selbergVolume_cancel_small nonzero headBelow]; ring

/-- At most (1/a) prime divisors of `N` exceed (e^{alog N}).
The accumulated correction is the numerator of the R009 function (E). -/
theorem upperSwitchSelbergLargeCorrection_le {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ)) :
    upperSwitchSelbergLargeCorrection N (upperSwitchSelbergCutoff (log (N : ℝ))) ≤
      exp (1 / ((3 / 32) * (upperSwitchSelbergCutoff (log (N : ℝ)) - 2))) := by
  let cutoff := upperSwitchSelbergCutoff (log (N : ℝ))
  let large := selbergLargeDivisors N cutoff
  have NNonzero : N ≠ 0 := by
    rintro rfl
    norm_num at lengthLower
  have cutoffLower : 7 ≤ cutoff := upperSwitchSelbergCutoff_ge_seven lengthLower
  have cutoffDenominator : 0 < cutoff - 2 := by linarith only [cutoffLower]
  have productBound : (∏ p ∈ large, p) ≤ N := by
    calc
      _ ≤ ∏ p ∈ N.primeFactors, p :=
        prod_le_prod_of_subset_of_one_le (filter_subset _ _)
          (fun p member _ => (Nat.prime_of_mem_primeFactors member).one_le)
      _ ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero NNonzero) (Nat.prod_primeFactors_dvd N)
  have productPositive : 0 < ∏ p ∈ large, p :=
    prod_pos fun _ member => (Nat.prime_of_mem_primeFactors (mem_filter.mp member).1).pos
  have logProduct :
      (∑ p ∈ large, log (p : ℝ)) = log ((∏ p ∈ large, p : ℕ) : ℝ) := by
    push_cast
    exact (log_prod (fun _ member => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp member).1).ne_zero)).symm
  have logCount : (large.card : ℝ) * ((3 / 32) * log (N : ℝ)) ≤ log (N : ℝ) := by
    calc
      _ = ∑ p ∈ large, log cutoff := by
        rw [sum_const, nsmul_eq_mul]
        simp [cutoff, upperSwitchSelbergCutoff]
      _ ≤ ∑ p ∈ large, log (p : ℝ) := sum_le_sum fun _ member =>
        log_le_log (by linarith) (mem_filter.mp member).2.2.le
      _ ≤ _ := by
        rw [logProduct]
        exact log_le_log (by exact_mod_cast productPositive) (by exact_mod_cast productBound)
  have countBound : (large.card : ℝ) ≤ 1 / (3 / 32) := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3 / 32)).mpr
    apply le_of_mul_le_mul_right ?_ (show 0 < log (N : ℝ) by linarith)
    simpa [mul_assoc] using logCount
  have localLog {p : ℕ} (member : p ∈ large) :
      log (upperSwitchSelbergSurvival p)⁻¹ ≤ 1 / (cutoff - 2) := by
    obtain ⟨aboveSeven, aboveCutoff⟩ := (mem_filter.mp member).2
    rw [upperSwitchSelbergSurvival_inv ((by decide : 2 < 7).trans aboveSeven)]
    have positive : 0 < 1 + 1 / ((p : ℝ) - 2) := by
      have lower : (7 : ℝ) < p := by exact_mod_cast aboveSeven
      exact add_pos_of_pos_of_nonneg zero_lt_one (one_div_nonneg.mpr (by linarith only [lower]))
    have bound := log_le_sub_one_of_pos positive
    have reciprocal := one_div_le_one_div_of_le (show 0 < cutoff - 2 by linarith)
      (sub_le_sub_right aboveCutoff.le 2)
    linarith only [bound, reciprocal]
  change upperSwitchSelbergLargeCorrection N cutoff ≤ exp (1 / ((3 / 32) * (cutoff - 2)))
  rw [← exp_log (upperSwitchSelbergLargeCorrection_pos N cutoff)]
  apply exp_le_exp.mpr
  unfold upperSwitchSelbergLargeCorrection
  rw [log_prod (fun p member => (inv_pos.mpr (upperSwitchSelbergSurvival_pos
    ((by decide : 2 < 7).trans (mem_filter.mp member).2.1))).ne')]
  change (∑ p ∈ large, log (upperSwitchSelbergSurvival p)⁻¹) ≤ _
  calc
    _ ≤ ∑ _p ∈ large, 1 / (cutoff - 2) := sum_le_sum fun _ member => localLog member
    _ ≤ (1 / (3 / 32)) * (1 / (cutoff - 2)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right countBound (one_div_nonneg.mpr cutoffDenominator.le)
    _ = _ := by simp only [one_div, mul_inv]

/-- Removing every prime of `N` above seven costs the familiar conductor product. -/
theorem upperSwitchSelbergDenominator_le_KN {N : ℕ} (nonzero : N ≠ 0) (level : ℝ) :
    upperSwitchSelbergDenominator 1 level ≤
      upperSwitchSelbergLargeCorrection N 7 * upperSwitchSelbergDenominator N level := by
  have removed := selbergDenominator_le_remove_factors (N.primeFactors.filter (7 < ·)) level
    (fun p member => ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp member).1,
      (by decide : 2 < 7).trans (mem_filter.mp member).2⟩)
  rw [selbergDenominator_eq_prime_product nonzero] at removed
  have factors : selbergLargeDivisors N 7 = N.primeFactors.filter (7 < ·) := by
    ext p
    simp only [selbergLargeDivisors, mem_filter]
    norm_cast
    tauto
  rw [upperSwitchSelbergLargeCorrection, factors]
  exact removed

#print axioms upperSwitchSelbergDenominator_le_KN
#print axioms upperSwitchSelbergEulerRemoval
#print axioms upperSwitchSelbergLargeCorrection_le

end

end ChenSections.MiddleRevised
