import OrdinaryTerminal

namespace UnifiedSievePilot

open Finset Real
open scoped Classical ArithmeticFunction.vonMangoldt

noncomputable section

def ordinaryMangoldtWeight (N n : ℕ) : ℝ :=
  Λ n * ((n : ℝ) / N) * (1 - (n : ℝ) / N)

theorem ordinaryMangoldtWeight_nonneg {N n : ℕ} (below : n < N) :
    0 ≤ ordinaryMangoldtWeight N n := by
  have positive : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have ratio : (n : ℝ) / N ≤ 1 := (div_le_one positive).mpr (by exact_mod_cast below.le)
  exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) (sub_nonneg.mpr ratio)

private theorem ordinaryMangoldtWeight_le (N n : ℕ) :
    ordinaryMangoldtWeight N n ≤ Λ n / 4 := by
  unfold ordinaryMangoldtWeight
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (show (n : ℝ) / N * (1 - (n : ℝ) / N) ≤ 1 / 4 by
    nlinarith only [sq_nonneg ((n : ℝ) / N - 1 / 2)]) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (by ring)

private theorem ordinaryMangoldtWeight_le_log {N n : ℕ} (below : n < N) :
    ordinaryMangoldtWeight N n ≤ log (N : ℝ) / 4 := by
  have logNonnegative := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  have bound : Λ n ≤ log (N : ℝ) := by
    by_cases zero : n = 0
    · simpa [zero] using logNonnegative
    · exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero zero)) (by exact_mod_cast below.le))
  exact (ordinaryMangoldtWeight_le N n).trans (div_le_div_of_nonneg_right bound (by norm_num))

private theorem ordinaryPrimePower_chain {N p : ℕ} (positive : 0 < N) (prime : p.Prime)
    (support : Finset ℕ) (contains : ∀ n ∈ support, ∃ k : ℕ, n = p ^ k ∧ n ≤ N) :
    (∑ n ∈ support, ordinaryMangoldtWeight N n) ≤ log (N : ℝ) / 4 := by
  have subset : support ⊆ (p ^ Nat.log p N).divisors := by
    intro n mem
    obtain ⟨k, rfl, below⟩ := contains n mem
    exact Nat.mem_divisors.mpr ⟨pow_dvd_pow p (Nat.le_log_of_pow_le prime.one_lt below),
      pow_ne_zero _ prime.ne_zero⟩
  have chainMass :=
    (sum_le_sum_of_subset_of_nonneg subset
      (f := fun n : ℕ => Λ n) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans_eq
      ArithmeticFunction.vonMangoldt_sum
  have logCompare := (Real.log_le_log (Nat.cast_pos.mpr (pow_pos prime.pos (Nat.log p N)))
    (show ((p ^ Nat.log p N : ℕ) : ℝ) ≤ N by exact_mod_cast Nat.pow_log_le_self p positive.ne'))
  refine (sum_le_sum (fun n _ => ordinaryMangoldtWeight_le N n)).trans ?_
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (chainMass.trans logCompare) (by norm_num)

def ordinaryProperPowers (N : ℕ) : Finset ℕ :=
  (range N).filter fun n => IsPrimePow n ∧ ¬n.Prime

private theorem ordinaryProperPower_hasRoot {N n : ℕ} (member : n ∈ ordinaryProperPowers N) :
    ∃ p ∈ (Icc 1 N.sqrt).filter Nat.Prime, ∃ k : ℕ, n = p^k := by
  obtain ⟨rangeMember, power, nonprime⟩ := mem_filter.mp member
  obtain ⟨p, k, prime, kPositive, same⟩ := (isPrimePow_nat_iff n).mp power
  have kLarge : 2 ≤ k := by
    by_contra! tooSmall
    have equal : k = 1 := by omega
    subst k
    simp at same
    exact nonprime (same ▸ prime)
  have square : p ^ 2 ≤ N := (Nat.pow_le_pow_right prime.pos kLarge).trans
    (same ▸ (mem_range.mp rangeMember).le)
  refine ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨prime.one_le, Nat.le_sqrt.mpr ?_⟩, prime⟩, k, same.symm⟩
  simpa [pow_two] using square

/-- Each genuine proper prime power contributes through a single base at
most sqrt(N); the full chain at one base costs log(N)/4. -/
theorem ordinaryProperPowers_le {N : ℕ} (positive : 0 < N) :
    (∑ n ∈ ordinaryProperPowers N, ordinaryMangoldtWeight N n) ≤
      (N.sqrt : ℝ) * (log (N : ℝ) / 4) := by
  let roots := (Icc 1 N.sqrt).filter Nat.Prime
  have point (n : ℕ) (member : n ∈ ordinaryProperPowers N) :
      ordinaryMangoldtWeight N n ≤
        ∑ p ∈ roots, if ∃ k : ℕ, n = p ^ k then ordinaryMangoldtWeight N n else 0 := by
    obtain ⟨p, root, power⟩ := ordinaryProperPower_hasRoot member
    have nonnegative := ordinaryMangoldtWeight_nonneg (mem_range.mp (mem_filter.mp member).1)
    have oneTerm := single_le_sum (f := fun p : ℕ =>
        if ∃ k : ℕ, n = p ^ k then ordinaryMangoldtWeight N n else 0)
      (fun q _ => by split <;> positivity) root
    simpa only [ite_eq_left power] using oneTerm
  have cardinal : (roots.card : ℝ) ≤ N.sqrt := by
    exact_mod_cast (show roots.card ≤ N.sqrt by
      simpa using card_le_card (filter_subset Nat.Prime (Icc 1 N.sqrt)))
  calc
    _ ≤ _ := sum_le_sum point
    _ = ∑ p ∈ roots, ∑ n ∈ ordinaryProperPowers N,
        if ∃ k : ℕ, n = p ^ k then ordinaryMangoldtWeight N n else 0 := sum_comm
    _ ≤ ∑ _p ∈ roots, log (N : ℝ) / 4 := by
      apply sum_le_sum
      intro p root
      rw [← sum_filter]
      apply ordinaryPrimePower_chain positive (mem_filter.mp root).2
      intro n member
      obtain ⟨inside, k, equal⟩ := mem_filter.mp member
      exact ⟨k, equal, (mem_range.mp (mem_filter.mp inside).1).le⟩
    _ = (roots.card : ℝ) * (log (N : ℝ) / 4) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right cardinal
      (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr positive)) (by norm_num))

def ordinaryMangoldtInputs (N : ℕ) : Finset ℕ :=
  (range N).filter fun n => n.Coprime N ∧
    ∀ q ∈ (N - n).primeFactors, exp ((3 / 32) * log (N : ℝ)) < (q : ℝ)

def ordinaryRootMinusMarks (N n : ℕ) : ℝ :=
  1 - ∑ q ∈ (N - n).primeFactors, centralOrdinaryComplementMark (log (N : ℝ)) q

def ordinaryUnprunedMangoldtScore (N : ℕ) : ℝ :=
  ∑ n ∈ ordinaryMangoldtInputs N, ordinaryMangoldtWeight N n * ordinaryRootMinusMarks N n

def ordinaryPrunedMangoldtScore (N : ℕ) (bases : Finset ℕ) : ℝ :=
  ∑ n ∈ (ordinaryMangoldtInputs N).filter (fun n => ∀ p ∈ bases, ¬p ∣ n),
    ordinaryMangoldtWeight N n * ordinaryRootMinusMarks N n

private theorem ordinaryMark_nonnegative (length : ℝ) (p : ℕ) : 0 ≤ centralOrdinaryComplementMark length p := by
  have upper := revisedUpperLongWeight_le_one length p
  unfold revisedUpperLongWeight at upper
  unfold centralOrdinaryComplementMark
  split <;> linarith only [upper]

private theorem ordinaryRootMinusMarks_le_one (N n : ℕ) : ordinaryRootMinusMarks N n ≤ 1 := by
  apply sub_le_self
  exact sum_nonneg fun q _ => ordinaryMark_nonnegative (log (N : ℝ)) q

private theorem ordinaryRootMinusMarks_lower {N n : ℕ} (lengthPositive : 0 < log (N : ℝ))
    (member : n ∈ ordinaryMangoldtInputs N) :
    -(6 : ℝ) ≤ ordinaryRootMinusMarks N n := by
  obtain ⟨inRange, _, sifted⟩ := mem_filter.mp member
  by_cases unit : 2 ≤ N - n
  · have bound := actualRootAndMarks_le_six lengthPositive unit sifted
    unfold ordinaryRootMinusMarks
    linarith only [bound]
  · have same : N - n = 1 := by have := mem_range.mp inRange; omega
    simp [ordinaryRootMinusMarks, same]
    norm_num

private theorem ordinaryMangoldt_chain_restore {N p : ℕ} (positive : 0 < N) (prime : p.Prime)
    (inputs : Finset ℕ) (below : ∀ n ∈ inputs, n ≤ N) :
    (∑ n ∈ inputs.filter (fun n => p ∣ n), ordinaryMangoldtWeight N n) ≤ log (N : ℝ) / 4 := by
  let dropped := inputs.filter (fun n => p ∣ n)
  have reduced : (∑ n ∈ dropped.filter IsPrimePow, ordinaryMangoldtWeight N n) =
      ∑ n ∈ dropped, ordinaryMangoldtWeight N n := by
    apply sum_subset (filter_subset ..)
    intro n member notPower
    have no : ¬IsPrimePow n := fun is => notPower (mem_filter.mpr ⟨member, is⟩)
    simp [ordinaryMangoldtWeight, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr no]
  change (∑ n ∈ dropped, ordinaryMangoldtWeight N n) ≤ _
  rw [← reduced]
  apply ordinaryPrimePower_chain positive prime
  intro n member
  obtain ⟨nDropped, power⟩ := mem_filter.mp member
  obtain ⟨nInput, divides⟩ := mem_filter.mp nDropped
  obtain ⟨q, k, qPrime, _, rfl⟩ := (isPrimePow_nat_iff n).mp power
  have same := (Nat.prime_dvd_prime_iff_eq prime qPrime).mp (prime.dvd_of_dvd_pow divides)
  exact ⟨k, by rw [same], below _ nInput⟩

theorem ordinaryPrunedMangoldtScore_le_unpruned {N : ℕ} (lengthPositive : 0 < log (N : ℝ))
    (bases : Finset ℕ) (prime : ∀ p ∈ bases, p.Prime) :
    ordinaryPrunedMangoldtScore N bases ≤ ordinaryUnprunedMangoldtScore N +
      6 * ((bases.card : ℝ) * (log (N : ℝ) / 4)) := by
  let retained (n : ℕ) := ∀ p ∈ bases, ¬p ∣ n
  let thrown := (ordinaryMangoldtInputs N).filter (fun n => ¬retained n)
  let term (n : ℕ) := ordinaryMangoldtWeight N n * ordinaryRootMinusMarks N n
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthPositive)
  have point (n : ℕ) (member : n ∈ thrown) :
      ordinaryMangoldtWeight N n ≤ ∑ p ∈ bases, if p ∣ n then ordinaryMangoldtWeight N n else 0 := by
    obtain ⟨original, notRetained⟩ := mem_filter.mp member
    change ¬∀ p ∈ bases, ¬p ∣ n at notRetained
    push Not at notRetained
    obtain ⟨p, base, divides⟩ := notRetained
    have nonnegative := ordinaryMangoldtWeight_nonneg (mem_range.mp (mem_filter.mp original).1)
    simpa only [ite_eq_left divides] using
      (single_le_sum (s := bases) (f := fun q : ℕ => if q ∣ n then ordinaryMangoldtWeight N n else 0)
        (fun _ _ => by split <;> positivity) base)
  have mass := sum_le_sum point
  rw [sum_comm] at mass
  have allChains : (∑ p ∈ bases, ∑ n ∈ thrown, if p ∣ n then ordinaryMangoldtWeight N n else 0) ≤
      (bases.card : ℝ) * (log (N : ℝ) / 4) := by
    calc
      _ ≤ ∑ _p ∈ bases, log (N : ℝ) / 4 := by
        apply sum_le_sum
        intro p member
        rw [← sum_filter]
        exact ordinaryMangoldt_chain_restore positive (prime p member) thrown (fun n nMember =>
          (mem_range.mp (mem_filter.mp (mem_filter.mp nMember).1).1).le)
      _ = _ := by simp
  have lower : -(6 : ℝ) * (∑ n ∈ thrown, ordinaryMangoldtWeight N n) ≤
      ∑ n ∈ thrown, term n := by
    rw [mul_sum]
    apply sum_le_sum
    intro n member
    have inRaw := (mem_filter.mp member).1
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left
      (ordinaryRootMinusMarks_lower lengthPositive inRaw)
      (ordinaryMangoldtWeight_nonneg (mem_range.mp (mem_filter.mp inRaw).1)))
  have parts := sum_filter_add_sum_filter_not (ordinaryMangoldtInputs N) retained term
  change ordinaryPrunedMangoldtScore N bases + (∑ n ∈ thrown, term n) =
    ordinaryUnprunedMangoldtScore N at parts
  linarith only [parts, lower, mass.trans allChains]

/-- Restores the deleted chains and discards every proper power and the unit
complement before deducting the actual repeated-factor charge. -/
theorem actualOrdinaryScore_ge_prunedMangoldt {N : ℕ} (lengthPositive : 0 < log (N : ℝ))
    (bases : Finset ℕ) (prime : ∀ p ∈ bases, p.Prime) :
    ordinaryPrunedMangoldtScore N bases -
      (((N.sqrt : ℝ) + 1) * (log (N : ℝ) / 4) +
        6 * ((bases.card : ℝ) * (log (N : ℝ) / 4))) -
      actualOrdinarySquareDeduction N ≤ actualOrdinaryScore N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthPositive)
  let good (n : ℕ) := n.Prime ∧ 2 ≤ N - n
  have inputFilter : (ordinaryMangoldtInputs N).filter good = siftedPrimeInputs N := by
    ext n
    simp only [ordinaryMangoldtInputs, siftedPrimeInputs, good, mem_filter]
    tauto
  have primePart :
      ∑ n ∈ (ordinaryMangoldtInputs N).filter good, ordinaryMangoldtWeight N n * ordinaryRootMinusMarks N n =
        actualOrdinaryScore N + actualOrdinarySquareDeduction N := by
    rw [inputFilter]
    unfold actualOrdinaryScore actualOrdinarySquareDeduction
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n member
    have nPrime := (mem_filter.mp member).2.1
    simp only [ordinaryMangoldtWeight, quadraticPrimeWeight, ArithmeticFunction.vonMangoldt_apply_prime nPrime,
      ordinaryRootMinusMarks, revisedUpperPointScore]
    ring
  have point (n : ℕ) (member : n ∈ ordinaryMangoldtInputs N) :
      ordinaryMangoldtWeight N n * ordinaryRootMinusMarks N n ≤
      (if good n then ordinaryMangoldtWeight N n * ordinaryRootMinusMarks N n else 0) +
      (if IsPrimePow n ∧ ¬n.Prime then ordinaryMangoldtWeight N n else 0) +
      (if n = N - 1 then log (N : ℝ) / 4 else 0) := by
    have below := mem_range.mp (mem_filter.mp member).1
    have nonnegative := ordinaryMangoldtWeight_nonneg below
    have weightTerm := mul_le_of_le_one_right nonnegative (ordinaryRootMinusMarks_le_one N n)
    have unitNonnegative : 0 ≤ (if n = N - 1 then log (N : ℝ) / 4 else 0) := by split <;> positivity
    by_cases nPrime : n.Prime
    · by_cases complement : 2 ≤ N - n
      · simpa [good, nPrime, complement] using le_add_of_nonneg_right
          (a := ordinaryMangoldtWeight N n * ordinaryRootMinusMarks N n) unitNonnegative
      · have unit : n = N - 1 := by omega
        rw [ite_eq_right (fun h => complement h.2), ite_eq_right (fun h => h.2 nPrime), ite_eq_left unit]
        simpa only [zero_add] using weightTerm.trans (ordinaryMangoldtWeight_le_log below)
    · by_cases nPower : IsPrimePow n
      · simpa [good, nPrime, nPower] using weightTerm.trans (le_add_of_nonneg_right unitNonnegative)
      · simpa [good, nPrime, nPower, ordinaryMangoldtWeight,
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr nPower] using unitNonnegative
  have estimate := sum_le_sum point
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, primePart] at estimate
  have proper : (∑ n ∈ (ordinaryMangoldtInputs N).filter (fun n => IsPrimePow n ∧ ¬n.Prime),
      ordinaryMangoldtWeight N n) ≤ (N.sqrt : ℝ) * (log (N : ℝ) / 4) := by
    refine (sum_le_sum_of_subset_of_nonneg (t := ordinaryProperPowers N) ?_ ?_).trans
      (ordinaryProperPowers_le positive)
    · intro n member
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp member).1).1, (mem_filter.mp member).2⟩
    · intro n member _
      exact ordinaryMangoldtWeight_nonneg (mem_range.mp (mem_filter.mp member).1)
  have unit : (∑ n ∈ ordinaryMangoldtInputs N, if n = N - 1 then log (N : ℝ) / 4 else 0) ≤
      log (N : ℝ) / 4 := by
    simp only [sum_ite_eq']
    split <;> first | exact le_rfl | positivity
  have pruned := ordinaryPrunedMangoldtScore_le_unpruned lengthPositive bases prime
  unfold ordinaryUnprunedMangoldtScore at pruned
  linarith only [pruned, estimate, proper, unit]

#print axioms ordinaryProperPowers_le
#print axioms ordinaryPrunedMangoldtScore_le_unpruned
#print axioms actualOrdinaryScore_ge_prunedMangoldt

end
end UnifiedSievePilot
