import ChenSections.MiddleRevisedCentralFrequencyEuler
import ChenSections.MiddleRevisedCentralFrequencyPairSieve
import ChenSections.MiddleRevisedCentralSelbergG7Finite

namespace ChenSections.MiddleRevised

open Finset
open scoped Classical

noncomputable section

/-- The coprime denominator harmonic sum before replacing it by the explicit cap. -/
def commonFrequencyCoprimeHarmonic (N : ℕ) (level : ℝ) : ℝ :=
  ∑ n ∈ (commonFrequencyCoprimePrefix level).filter (fun n => n.Coprime N), 1 / (n : ℝ)

theorem commonFrequency_coprimeHarmonic_nonneg (N : ℕ) (level : ℝ) :
    0 ≤ commonFrequencyCoprimeHarmonic N level := Finset.sum_nonneg (fun _ _ => by positivity)

theorem commonFrequency_coprimeHarmonic_le_unrestricted (N : ℕ) (level : ℝ) :
    commonFrequencyCoprimeHarmonic N level ≤ upperSwitchSelbergCoprimeHarmonic level := by
  rw [← commonFrequency_coprimePrefix_sum_reciprocal]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)

theorem commonFrequency_index_factors_subset {N n : ℕ} {level : ℝ} (member : n ∈ upperSwitchSelbergIndices N level) :
    n.primeFactors ⊆ upperSwitchSelbergG7PrimeSupport level := by
  intro p factor
  obtain ⟨prime, above, _, below⟩ := upperSwitchSelbergIndex_primeFacts member factor
  exact mem_upperSwitchSelbergG7PrimeSupport.mpr ⟨prime, above, below⟩

theorem commonFrequency_powerset_dvd {n : ℕ} {selected : Finset ℕ}
    (inFactors : selected ⊆ n.primeFactors) : (∏ p ∈ selected, p) ∣ n :=
  (Finset.prod_dvd_prod_of_subset _ _ _ inFactors).trans (Nat.prod_primeFactors_dvd n)

/-- Expand the actual Selberg weights as a positive divisor sum, with the same conductor cutoff. -/
theorem commonFrequency_multiplicative_sum_eq {N : ℕ} {level : ℝ} (points : Finset ℕ)
    (indexed : points ⊆ upperSwitchSelbergIndices N level) (localWeight weight : ℕ → ℝ) :
    let primes := upperSwitchSelbergG7PrimeSupport level
    (∑ n ∈ points, (∏ p ∈ n.primeFactors, (1 + localWeight p)) * weight n) =
      ∑ selected ∈ primes.powerset.filter (fun selected : Finset ℕ => ((∏ p ∈ selected, p : ℕ) : ℝ) ≤ level),
        (∏ p ∈ selected, localWeight p) * (∑ n ∈ points.filter (fun n => selected ⊆ n.primeFactors), weight n) := by
  intro primes
  let term (selected : Finset ℕ) := (∏ p ∈ selected, localWeight p) *
    (∑ n ∈ points.filter (fun n => selected ⊆ n.primeFactors), weight n)
  calc
    _ = ∑ n ∈ points, ∑ selected ∈ primes.powerset,
          if selected ⊆ n.primeFactors then (∏ p ∈ selected, localWeight p) * weight n else 0 := by
      apply Finset.sum_congr rfl
      intro n member
      rw [Finset.prod_one_add, ← Finset.sum_filter, Finset.sum_mul]
      have subset := commonFrequency_index_factors_subset (indexed member)
      have filterEq : primes.powerset.filter (fun selected => selected ⊆ n.primeFactors) = n.primeFactors.powerset := by
        ext selected
        simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
        exact fun inFactors => inFactors.trans subset
      rw [filterEq]
    _ = ∑ selected ∈ primes.powerset, term selected := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro selected _
      dsimp only [term]
      rw [Finset.mul_sum, Finset.sum_filter]
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro selected member outside
      have beyond : level < ((∏ p ∈ selected, p : ℕ) : ℝ) := by
        apply lt_of_not_ge
        exact fun atMost => outside (Finset.mem_filter.mpr ⟨member, atMost⟩)
      have empty : points.filter (fun n => selected ⊆ n.primeFactors) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n member
        obtain ⟨inPoints, inFactors⟩ := Finset.mem_filter.mp member
        obtain ⟨nPos, below, _, _⟩ := mem_upperSwitchSelbergIndices.mp (indexed inPoints)
        have divides := commonFrequency_powerset_dvd inFactors
        have notBeyond : ((∏ p ∈ selected, p : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (show 0 < n from nPos) divides
        exact beyond.not_ge (notBeyond.trans below)
      change term selected = 0
      dsimp only [term]
      rw [empty, Finset.sum_empty, mul_zero]

/-- Divide a finite selection of multiples by their common divisor. -/
theorem commonFrequency_divisor_quotients {N d : ℕ} {lower upper : ℝ} (dPos : 0 < d) (points : Finset ℕ)
    (support : ∀ n ∈ points, n ∈ commonFrequencyCoprimeInterval lower upper ∧ n.Coprime N ∧ d ∣ n) :
    Set.InjOn (fun n : ℕ => n / d) points ∧
      points.image (fun n : ℕ => n / d) ⊆
        (commonFrequencyCoprimeInterval (lower / d) (upper / d)).filter (fun q => q.Coprime N) := by
  constructor
  · intro n first m last equal
    have firstEq := Nat.div_mul_cancel (support n first).2.2
    have lastEq := Nat.div_mul_cancel (support m last).2.2
    exact firstEq.symm.trans (calc
      n / d * d = m / d * d := congrArg (fun q : ℕ => q * d) equal
      _ = m := lastEq)
  · intro q member
    obtain ⟨n, original, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨interval, nCoprime, divides⟩ := support n original
    obtain ⟨nPos, above, below, headCoprime⟩ := mem_commonFrequencyCoprimeInterval.mp interval
    have product := Nat.div_mul_cancel divides
    have quotientPos : 0 < n / d := by
      apply Nat.pos_of_ne_zero
      intro zero
      rw [zero, zero_mul] at product
      exact nPos.ne' product.symm
    have realPos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr dPos
    have scaledHead : (n / d * d).Coprime 210 := by simpa only [product] using headCoprime
    have scaledTail : (n / d * d).Coprime N := by simpa only [product] using nCoprime
    apply Finset.mem_filter.mpr
    refine ⟨mem_commonFrequencyCoprimeInterval.mpr ⟨quotientPos, ?_, ?_,
      (Nat.coprime_mul_iff_left.mp scaledHead).1⟩, (Nat.coprime_mul_iff_left.mp scaledTail).1⟩
    · rw [div_lt_iff₀ realPos, ← Nat.cast_mul, product]
      exact above
    · rw [le_div_iff₀ realPos, ← Nat.cast_mul, product]
      exact below

private theorem commonFrequency_interval_zero (upper : ℝ) :
    commonFrequencyCoprimeInterval 0 upper = commonFrequencyCoprimePrefix upper := by
  ext n
  rw [mem_commonFrequencyCoprimeInterval, mem_commonFrequencyCoprimePrefix]
  simp only [Nat.cast_pos, and_self_left]

/-- The positive divisor expansion costs one coprime harmonic sum and one Euler product. -/
theorem commonFrequency_multiplicative_harmonic_le (N : ℕ) {level : ℝ} (levelNonneg : 0 ≤ level)
    (localWeight : ℕ → ℝ) (nonneg : ∀ p ∈ upperSwitchSelbergG7PrimeSupport level, 0 ≤ localWeight p) :
    (∑ n ∈ upperSwitchSelbergIndices N level, (∏ p ∈ n.primeFactors, (1 + localWeight p)) / (n : ℝ)) ≤
      commonFrequencyCoprimeHarmonic N level *
        ∏ p ∈ upperSwitchSelbergG7PrimeSupport level, (1 + localWeight p / (p : ℝ)) := by
  let primes := upperSwitchSelbergG7PrimeSupport level
  let selectedSets := primes.powerset.filter (fun selected : Finset ℕ => ((∏ p ∈ selected, p : ℕ) : ℝ) ≤ level)
  let points := upperSwitchSelbergIndices N level
  have expanded := commonFrequency_multiplicative_sum_eq (N := N) (level := level)
    points (Subset.rfl) localWeight (fun n => 1 / (n : ℝ))
  simp only [mul_one_div] at expanded
  rw [expanded]
  change (∑ selected ∈ selectedSets, _) ≤ _
  have inner (selected : Finset ℕ) (selectedMem : selected ∈ selectedSets) :
      (∑ n ∈ points.filter (fun n => selected ⊆ n.primeFactors), 1 / (n : ℝ)) ≤
        commonFrequencyCoprimeHarmonic N level / ((∏ p ∈ selected, p : ℕ) : ℝ) := by
    let d := ∏ p ∈ selected, p
    let multiples := points.filter (fun n => selected ⊆ n.primeFactors)
    have inPrimes := Finset.mem_powerset.mp (Finset.mem_filter.mp selectedMem).1
    have dPos : 0 < d := Finset.prod_pos (fun p member => (mem_upperSwitchSelbergG7PrimeSupport.mp (inPrimes member)).1.pos)
    have support (n : ℕ) (member : n ∈ multiples) : n ∈ commonFrequencyCoprimeInterval 0 level ∧ n.Coprime N ∧ d ∣ n := by
      obtain ⟨inPoints, inFactors⟩ := Finset.mem_filter.mp member
      obtain ⟨nPos, below, _, coprime⟩ := mem_upperSwitchSelbergIndices.mp inPoints
      obtain ⟨head, tail⟩ := Nat.coprime_mul_iff_right.mp coprime
      exact ⟨mem_commonFrequencyCoprimeInterval.mpr ⟨nPos, by exact_mod_cast (show 0 < n from nPos), below, head⟩,
        tail, commonFrequency_powerset_dvd inFactors⟩
    obtain ⟨injective, inclusion⟩ := commonFrequency_divisor_quotients dPos multiples support
    simp only [zero_div, commonFrequency_interval_zero] at inclusion
    have quotientLe : level / (d : ℝ) ≤ level := div_le_self levelNonneg (by exact_mod_cast dPos)
    have extend : (commonFrequencyCoprimePrefix (level / (d : ℝ))).filter (fun n => n.Coprime N) ⊆
        (commonFrequencyCoprimePrefix level).filter (fun n => n.Coprime N) := by
      intro n member
      obtain ⟨inside, coprime⟩ := mem_filter.mp member
      obtain ⟨nPos, below, head⟩ := mem_commonFrequencyCoprimePrefix.mp inside
      exact mem_filter.mpr ⟨mem_commonFrequencyCoprimePrefix.mpr ⟨nPos, below.trans quotientLe, head⟩, coprime⟩
    calc
      _ = (∑ q ∈ multiples.image (fun n : ℕ => n / d), 1 / (q : ℝ)) / (d : ℝ) := by
        rw [Finset.sum_div, Finset.sum_image injective]
        apply Finset.sum_congr rfl
        intro n member
        rw [div_div, ← Nat.cast_mul, Nat.div_mul_cancel (support n member).2.2]
      _ ≤ _ := div_le_div_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (inclusion.trans extend) (fun _ _ _ => by positivity)) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ selected ∈ selectedSets,
      (∏ p ∈ selected, localWeight p) * (commonFrequencyCoprimeHarmonic N level / ((∏ p ∈ selected, p : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro selected member
        exact mul_le_mul_of_nonneg_left (inner selected member)
          (Finset.prod_nonneg (fun p inSelected => nonneg p (Finset.mem_powerset.mp (mem_filter.mp member).1 inSelected)))
    _ ≤ ∑ selected ∈ primes.powerset,
      (∏ p ∈ selected, localWeight p) * (commonFrequencyCoprimeHarmonic N level / ((∏ p ∈ selected, p : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro selected member _
        exact mul_nonneg (Finset.prod_nonneg (fun p inSelected => nonneg p (Finset.mem_powerset.mp member inSelected)))
          (div_nonneg (commonFrequency_coprimeHarmonic_nonneg N level) (Nat.cast_nonneg _))
    _ = _ := by
      rw [Finset.prod_one_add, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro selected _
      rw [Nat.cast_prod, Finset.prod_div_distrib]
      ring

#print axioms commonFrequency_multiplicative_sum_eq
#print axioms commonFrequency_divisor_quotients
#print axioms commonFrequency_multiplicative_harmonic_le

end

end ChenSections.MiddleRevised
