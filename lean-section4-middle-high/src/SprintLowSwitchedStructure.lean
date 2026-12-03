import SamplePhysicalPriceAssembly

/-! Exact expansion of the moving-radius switched sieve and its normalization. -/
namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

theorem sprintSwitched_geometry {length : ℝ} (lower : 42 ≤ length) :
    7 < exp ((3 / 32 : ℝ) * length) ∧
      exp ((3 / 32 : ℝ) * length) ≤ switchedRadius length := by
  have expOne : (2 : ℝ) ≤ exp 1 := by
    simpa only [one_add_one_eq_two] using add_one_le_exp (1 : ℝ)
  have expThree : (8 : ℝ) ≤ exp 3 := by
    calc
      (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) expOne 3
      _ = exp 3 := by rw [← exp_nat_mul]; norm_num
  constructor
  · exact (by norm_num : (7 : ℝ) < 8).trans_le
      (expThree.trans (exp_le_exp.mpr (by linarith)))
  · have halfExp : exp (-1) ≤ 1 / 2 := by
      rw [exp_neg, ← one_div]
      apply (div_le_iff₀ (exp_pos (1 : ℝ))).mpr
      linarith
    have ratio : (1 / 2 : ℝ) ≤
        (1 + exp ((length - 75) / 3)) / (49 / 30 + exp ((length - 75) / 3)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [(exp_pos ((length - 75) / 3)).le]
    unfold switchedRadius
    calc
      exp ((3 / 32 : ℝ) * length) ≤ exp ((-4 + 19 * length / 80) + (-1)) :=
        exp_le_exp.mpr (by linarith)
      _ = exp (-4 + 19 * length / 80) * exp (-1) := exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (halfExp.trans ratio) (exp_pos _).le

set_option maxHeartbeats 420000 in
/-- The full switched core is an exact sum of physical primitive-character
terms, with the actual head volume and moving Selberg denominator. -/
theorem sprintSwitched_characterExpansion {N : ℕ}
    (positive : 0 < log (N : ℝ))
    (cutoffLower : 7 < exp ((3 / 32 : ℝ) * log (N : ℝ)))
    (radiusLower : 7 ≤ ⌊switchedRadius (log (N : ℝ))⌋₊)
    (weight : (ℕ × ℕ × ℕ) → ℝ) :
    let length := log (N : ℝ)
    let radius := ⌊switchedRadius length⌋₊
    let eligible := switchedEligiblePrimes radius
    let indices := switchedDivisorIndices eligible radius
    let denominator := fun q : ℕ =>
      switchedDivisorMass eligible radius - switchedDivisorMass eligible (radius / q) / ((q : ℝ) - 2)
    Complex.ofReal (switchedCoreWithWeight N radius weight) =
      ∑ t ∈ switchedAmbientTriples N,
        Complex.ofReal (weight t * ((1 - revisedUpperLongWeight length t.1 / 3) *
          revisedUpperLongWeight length t.2.1 * revisedUpperLongWeight length t.2.2) / 4) *
          ∑ first ∈ indices, ∑ second ∈ indices,
            Complex.ofReal (switchedDivisorWeight first * switchedDivisorWeight second / denominator t.1 ^ 2) *
            ((ordinaryHeadVolume N : ℂ) *
              ∑ head ∈ (switchedActiveHead N).powerset, ∑ selected ∈ (first ∩ second).powerset,
                switchedHeadedPacketValue N radius t.1 t.2.1 t.2.2 head
                  (first ∩ second) selected ((first \ second) ∪ (second \ first))) := by
  intro length radius eligible indices denominator
  rw [switchedCoreWithWeight_eq_pairExpansion N radius weight, Complex.ofReal_sum]
  apply sum_congr rfl
  intro t member
  obtain ⟨q, r, s⟩ := t
  dsimp only [Prod.fst, Prod.snd]
  let input := q * r * s
  let headWeight := switchedHeadIndicator N (N - input)
  let outer := weight (q, r, s) * ((1 - revisedUpperLongWeight length q / 3) *
    revisedUpperLongWeight length r * revisedUpperLongWeight length s) / 4
  by_cases firstZero : revisedUpperLongWeight length r = 0
  · have zero : revisedUpperLongWeight (log (N : ℝ)) r = 0 := firstZero
    simp only [length, zero, mul_zero, zero_mul, zero_div, Complex.ofReal_zero]
  by_cases secondZero : revisedUpperLongWeight length s = 0
  · have zero : revisedUpperLongWeight (log (N : ℝ)) s = 0 := secondZero
    simp only [length, zero, mul_zero, zero_mul, zero_div, Complex.ofReal_zero]
  obtain ⟨primeProduct, inputBelow, qAboveCut, _, _⟩ := mem_filter.mp member
  obtain ⟨qMember, other⟩ := mem_product.mp primeProduct
  obtain ⟨rMember, sMember⟩ := mem_product.mp other
  have qPrime := (mem_filter.mp qMember).2
  have rPrime := (mem_filter.mp rMember).2
  have sPrime := (mem_filter.mp sMember).2
  have qAbove : 7 < q := by
    exact_mod_cast cutoffLower.trans qAboveCut
  have longPrimeAbove (p : ℕ) (prime : p.Prime) (nonzero : revisedUpperLongWeight length p ≠ 0) :
      radius < p := by
    have longGate : exp ((31 / 96 : ℝ) * length) < (p : ℝ) := by
      by_contra! notAbove
      exact nonzero (revisedUpperLongWeight_eq_zero positive prime.pos notAbove)
    have aboveRadius : switchedRadius length < exp ((31 / 96 : ℝ) * length) := by
      convert switchedRadius_lt_longGate positive using 2 <;> ring
    have realAbove : (radius : ℝ) < p :=
      (Nat.floor_le (switchedRadius_pos length).le).trans_lt (aboveRadius.trans longGate)
    exact_mod_cast realAbove
  have splitOuter :
      weight (q, r, s) * ((1 - revisedUpperLongWeight length q / 3) * revisedUpperLongWeight length r *
        revisedUpperLongWeight length s * headWeight) / 4 = outer * headWeight := by
    unfold outer
    ring
  have castExpansion :
      Complex.ofReal ((outer * headWeight) *
        ∑ first ∈ indices, ∑ second ∈ indices,
          (switchedDivisorWeight first * switchedDivisorWeight second / denominator q ^ 2) *
            switchedPairProduct N input radius first second) =
        Complex.ofReal outer *
          ∑ first ∈ indices, ∑ second ∈ indices,
            Complex.ofReal (switchedDivisorWeight first * switchedDivisorWeight second / denominator q ^ 2) *
              Complex.ofReal (headWeight * switchedPairProduct N input radius first second) := by
    have operation (outer head : ℝ) (inside : ℝ) : (outer * head) * inside = outer * (head * inside) := by ring
    rw [operation, Complex.ofReal_mul]
    congr 1
    simp only [Finset.mul_sum, Complex.ofReal_sum]
    apply sum_congr rfl
    intro first _
    apply sum_congr rfl
    intro second _
    simp only [Complex.ofReal_mul]
    ring
  change Complex.ofReal ((weight (q, r, s) * ((1 - revisedUpperLongWeight length q / 3) *
    revisedUpperLongWeight length r * revisedUpperLongWeight length s * headWeight) / 4) *
      (∑ first ∈ indices, ∑ second ∈ indices,
        (switchedDivisorWeight first * switchedDivisorWeight second / denominator q ^ 2) *
          switchedPairProduct N input radius first second)) = _
  rw [splitOuter, castExpansion]
  congr 1
  apply sum_congr rfl
  intro first firstIn
  apply sum_congr rfl
  intro second secondIn
  congr 1
  have pairEligible : first ∪ second ⊆ eligible := fun p inside =>
    (mem_union.mp inside).elim ((mem_powerset.mp (mem_filter.mp firstIn).1) ·)
      ((mem_powerset.mp (mem_filter.mp secondIn).1) ·)
  exact switchedHeadTimesPair_eq_headedExpansion qPrime qAbove rPrime sPrime radiusLower
    (longPrimeAbove r rPrime firstZero) (longPrimeAbove s sPrime secondZero) inputBelow.le first second pairEligible

private theorem sprintSwitched_characterFubini {α β : Type*} (triples : Finset α)
    (indices heads : Finset β) (selections : β → β → Finset β)
    (primeWeight : α → ℝ) (denominator : α → ℝ) (pairWeight : β → β → ℝ)
    (headVolume : ℝ) (packet : α → β → β → β → β → ℂ) :
    (∑ t ∈ triples, Complex.ofReal (primeWeight t) * ∑ first ∈ indices, ∑ second ∈ indices,
      Complex.ofReal (pairWeight first second / denominator t ^ 2) *
        (Complex.ofReal headVolume * ∑ head ∈ heads, ∑ selected ∈ selections first second,
          packet t first second head selected)) =
    Complex.ofReal headVolume * ∑ first ∈ indices, ∑ second ∈ indices,
      Complex.ofReal (pairWeight first second) * ∑ head ∈ heads, ∑ selected ∈ selections first second,
        ∑ t ∈ triples, Complex.ofReal (primeWeight t / denominator t ^ 2) *
          packet t first second head selected := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro first _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro second _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro head _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro selected _
  apply sum_congr rfl
  intro t _
  simp only [div_eq_mul_inv, Complex.ofReal_mul]
  ring

set_option maxHeartbeats 500000 in
/-- Each physical character packet has its own weighted prime triple.
The Selberg numerator and head volume are outside that prime sum. -/
theorem sprintSwitched_packetSums {N : ℕ}
    (positive : 0 < log (N : ℝ))
    (cutoffLower : 7 < exp ((3 / 32 : ℝ) * log (N : ℝ)))
    (radiusLower : 7 ≤ ⌊switchedRadius (log (N : ℝ))⌋₊)
    (weight : (ℕ × ℕ × ℕ) → ℝ) :
    let length := log (N : ℝ)
    let radius := ⌊switchedRadius length⌋₊
    let eligible := switchedEligiblePrimes radius
    let indices := switchedDivisorIndices eligible radius
    let denominator := fun q : ℕ =>
      switchedDivisorMass eligible radius - switchedDivisorMass eligible (radius / q) / ((q : ℝ) - 2)
    Complex.ofReal (switchedCoreWithWeight N radius weight) =
      Complex.ofReal (ordinaryHeadVolume N) *
        ∑ first ∈ indices, ∑ second ∈ indices,
          Complex.ofReal (switchedDivisorWeight first * switchedDivisorWeight second) *
            ∑ head ∈ (switchedActiveHead N).powerset, ∑ selected ∈ (first ∩ second).powerset,
              ∑ t ∈ switchedAmbientTriples N,
                Complex.ofReal (weight t * ((1 - revisedUpperLongWeight length t.1 / 3) *
                  revisedUpperLongWeight length t.2.1 * revisedUpperLongWeight length t.2.2) /
                  4 / denominator t.1 ^ 2) *
                switchedHeadedPacketValue N radius t.1 t.2.1 t.2.2 head
                  (first ∩ second) selected ((first \ second) ∪ (second \ first)) := by
  intro length radius eligible indices denominator
  rw [sprintSwitched_characterExpansion positive cutoffLower radiusLower weight]
  exact sprintSwitched_characterFubini (switchedAmbientTriples N) indices
    (switchedActiveHead N).powerset (fun first second => (first ∩ second).powerset)
    (fun t => weight t * ((1 - revisedUpperLongWeight length t.1 / 3) *
      revisedUpperLongWeight length t.2.1 * revisedUpperLongWeight length t.2.2) / 4)
    (fun t => denominator t.1)
    (fun first second => switchedDivisorWeight first * switchedDivisorWeight second)
    (ordinaryHeadVolume N)
    (fun t first second head selected => switchedHeadedPacketValue N radius t.1 t.2.1 t.2.2 head
      (first ∩ second) selected ((first \ second) ∪ (second \ first)))

private theorem sprintSwitched_diagonalTerm {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    (indices heads : Finset ι) (selected : ι → ι → Finset ι) (empty : ι)
    (headMember : empty ∈ heads) (selectedMember : ∀ first ∈ indices, empty ∈ selected first first)
    (packet : ι → ι → ι → ι → R) :
    (∑ first ∈ indices, ∑ second ∈ indices, ∑ head ∈ heads, ∑ choice ∈ selected first second,
      packet first second head choice) =
    (∑ first ∈ indices, packet first first empty empty) +
      ∑ first ∈ indices, ∑ second ∈ indices, ∑ head ∈ heads, ∑ choice ∈ selected first second,
        if second = first ∧ head = empty ∧ choice = empty then 0 else packet first second head choice := by
  have splitPacket (first second head choice : ι) :
      packet first second head choice =
          (if second = first ∧ head = empty ∧ choice = empty then packet first second head choice else 0) +
          (if second = first ∧ head = empty ∧ choice = empty then 0 else packet first second head choice) := by
    by_cases diagonal : second = first ∧ head = empty ∧ choice = empty <;> simp [diagonal]
  have separated :
      (∑ first ∈ indices, ∑ second ∈ indices, ∑ head ∈ heads, ∑ choice ∈ selected first second,
        packet first second head choice) =
      ∑ first ∈ indices, ∑ second ∈ indices, ∑ head ∈ heads, ∑ choice ∈ selected first second,
        ((if second = first ∧ head = empty ∧ choice = empty then packet first second head choice else 0) +
          (if second = first ∧ head = empty ∧ choice = empty then 0 else packet first second head choice)) := by
    apply sum_congr rfl
    intro first _
    apply sum_congr rfl
    intro second _
    apply sum_congr rfl
    intro head _
    apply sum_congr rfl
    intro choice _
    exact splitPacket first second head choice
  rw [separated]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro first firstMember
  rw [Finset.sum_eq_single first]
  · simp only [true_and]
    rw [Finset.sum_eq_single empty]
    · simp [Finset.sum_ite_eq', selectedMember first firstMember]
    · intro head _ different
      simp [different]
    · intro absent
      exact (absent headMember).elim
  · intro second _ different
    simp [different]
  · intro absent
    exact (absent firstMember).elim

set_option maxHeartbeats 550000 in
/-- Separate the exact conductor-one contribution from all other physical
packets. Both terms use the same ordered prime sum and moving amplitude. -/
theorem sprintSwitched_diagonalAndSpectrum {N : ℕ}
    (positive : 0 < log (N : ℝ))
    (cutoffLower : 7 < exp ((3 / 32 : ℝ) * log (N : ℝ)))
    (radiusLower : 7 ≤ ⌊switchedRadius (log (N : ℝ))⌋₊)
    (weight : (ℕ × ℕ × ℕ) → ℝ) :
    let radius := ⌊switchedRadius (log (N : ℝ))⌋₊
    let indices := switchedDivisorIndices (switchedEligiblePrimes radius) radius
    let packet := switchedCorePacketTerm N radius weight
    Complex.ofReal (switchedCoreWithWeight N radius weight) =
      Complex.ofReal (ordinaryHeadVolume N) *
        ((∑ first ∈ indices, packet first first ∅ ∅) +
          ∑ first ∈ indices, ∑ second ∈ indices, ∑ head ∈ (switchedActiveHead N).powerset,
            ∑ selected ∈ (first ∩ second).powerset,
              if second = first ∧ head = ∅ ∧ selected = ∅ then 0
                else packet first second head selected) := by
  intro radius indices packet
  have diagonal := sprintSwitched_diagonalTerm indices (switchedActiveHead N).powerset
    (fun first second => (first ∩ second).powerset) ∅ (by simp) (by simp) packet
  apply Eq.trans (sprintSwitched_packetSums positive cutoffLower radiusLower weight)
  refine Eq.trans ?_ (congrArg (Complex.ofReal (ordinaryHeadVolume N) * ·) diagonal)
  apply congrArg (Complex.ofReal (ordinaryHeadVolume N) * ·)
  apply sum_congr rfl
  intro first _
  apply sum_congr rfl
  intro second _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro head _
  rw [Finset.mul_sum]
  rfl

private theorem sprintSwitched_tailPrimeLarge {p : ℕ} (prime : p.Prime) (above : 7 < p) : 11 ≤ p := by
  by_contra! below
  interval_cases p <;> norm_num [Nat.prime_def_lt] at prime

/-- Exactly the omitted primes above the ordinary cutoff remain in the
switched denominator. The missing lower tail completes the all-active volume. -/
theorem sprintSwitched_normalization {N : ℕ}
    (numberPositive : 0 < N)
    (cutoffLower : (7 : ℝ) < exp ((3 / 32 : ℝ) * log (N : ℝ)))
    (cutoffLeRadius : exp ((3 / 32 : ℝ) * log (N : ℝ)) ≤ switchedRadius (log (N : ℝ))) :
    let radius := switchedRadius (log (N : ℝ))
    sieveScale N * switchedVirtualSurvivalProduct (switchedMissingPrimes N ⌊radius⌋₊).toList =
      ((N : ℝ) / 6) * ordinaryHeadVolume N * switchedAllActiveTailVolume N *
        switchedOmittedSurvival N radius := by
  intro radius
  let cutoff := exp ((3 / 32 : ℝ) * log (N : ℝ))
  let belowCutoff := ordinaryPrimePrefix ⌊cutoff⌋₊
  let missing := switchedMissingPrimes N ⌊radius⌋₊
  let omitted := omittedSwitchedPrimes N radius
  have cutoffNonnegative : 0 ≤ cutoff := (exp_pos _).le
  have radiusNonnegative : 0 ≤ radius := (switchedRadius_pos _).le
  have headBelow : 7 ≤ cutoff := cutoffLower.le
  have lowerPart : missing.filter (fun p => p ≤ ⌊cutoff⌋₊) =
      belowCutoff.filter (fun p => p ∣ N) := by
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨inMissing, below⟩
      obtain ⟨inUniverse, divides⟩ := mem_filter.mp inMissing
      obtain ⟨large, _, prime⟩ := switchedEligiblePrimes_spec inUniverse
      exact ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le below), by omega, prime⟩, divides⟩
    · rintro ⟨inPrefix, divides⟩
      obtain ⟨inRange, large, prime⟩ := mem_filter.mp inPrefix
      have below : p ≤ ⌊cutoff⌋₊ := Nat.le_of_lt_succ (mem_range.mp inRange)
      have radiusBound : p ≤ ⌊radius⌋₊ := below.trans (Nat.floor_mono cutoffLeRadius)
      refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨sprintSwitched_tailPrimeLarge prime large,
        radiusBound⟩, prime⟩, divides⟩, below⟩
  have upperPart : missing.filter (fun p => ¬p ≤ ⌊cutoff⌋₊) = omitted := by
    ext p
    change p ∈ missing.filter (fun p => ¬p ≤ ⌊cutoff⌋₊) ↔
      p ∈ N.primeFactors.filter (fun p : ℕ => cutoff < (p : ℝ) ∧ (p : ℝ) ≤ radius)
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨inMissing, above⟩
      obtain ⟨inUniverse, divides⟩ := mem_filter.mp inMissing
      obtain ⟨_, radiusBound, prime⟩ := switchedEligiblePrimes_spec inUniverse
      have largerCutoff := (Nat.floor_lt cutoffNonnegative).mp (lt_of_not_ge above)
      exact ⟨Nat.mem_primeFactors.mpr ⟨prime, divides, numberPositive.ne'⟩, largerCutoff,
        (Nat.le_floor_iff radiusNonnegative).mp radiusBound⟩
    · rintro ⟨isFactor, above, beforeRadius⟩
      obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp isFactor
      have aboveSeven : 7 < p := by exact_mod_cast cutoffLower.trans above
      exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨sprintSwitched_tailPrimeLarge prime aboveSeven,
        (Nat.le_floor_iff radiusNonnegative).mpr beforeRadius⟩, prime⟩, divides⟩,
        not_le_of_gt ((Nat.floor_lt cutoffNonnegative).mpr above)⟩
  have volume :
      (∏ p ∈ belowCutoff, (1 - ordinaryLocalDensity N p)) =
        ∏ p ∈ belowCutoff.filter (fun p => ¬p ∣ N), switchedVirtualSurvival p :=
    density_product_eq_filter N belowCutoff
      (fun p member => (show 2 < 7 by decide).trans (mem_filter.mp member).2.1)
  have virtualProduct :
      switchedVirtualSurvivalProduct missing.toList =
        (∏ p ∈ belowCutoff.filter (fun p => p ∣ N), switchedVirtualSurvival p) *
          ∏ p ∈ omitted, switchedVirtualSurvival p := by
    unfold switchedVirtualSurvivalProduct
    have fromList : (missing.toList.map switchedVirtualSurvival).prod =
        ∏ p ∈ missing, switchedVirtualSurvival p := by simp
    rw [fromList, ← prod_filter_mul_prod_filter_not missing (fun p => p ≤ ⌊cutoff⌋₊),
      lowerPart, upperPart]
  have wholeVolume :
      (∏ p ∈ belowCutoff.filter (fun p => p ∣ N), switchedVirtualSurvival p) *
        (∏ p ∈ belowCutoff.filter (fun p => ¬p ∣ N), switchedVirtualSurvival p) =
          switchedAllActiveTailVolume N :=
    prod_filter_mul_prod_filter_not belowCutoff (fun p => p ∣ N) _
  rw [ordinaryScale_head_mul_tail headBelow]
  change ((N : ℝ) / 6) * ordinaryHeadVolume N * (∏ p ∈ belowCutoff, (1 - ordinaryLocalDensity N p)) *
      switchedVirtualSurvivalProduct missing.toList =
        ((N : ℝ) / 6) * ordinaryHeadVolume N * switchedAllActiveTailVolume N *
          ∏ p ∈ omitted, switchedVirtualSurvival p
  rw [volume, virtualProduct, ← wholeVolume]
  ring

#print axioms sprintSwitched_geometry
#print axioms sprintSwitched_diagonalAndSpectrum
#print axioms sprintSwitched_normalization

end

end UnifiedSievePilot