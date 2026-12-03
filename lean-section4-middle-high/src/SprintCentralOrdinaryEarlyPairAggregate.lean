import SprintCentralOrdinaryEarlyNewPairs

namespace UnifiedSievePilot

open Real Finset

attribute [local irreducible] centralEarlyPairBlock

noncomputable section

def centralEarlyFrozenPairCost (length : ℝ) (last : ℕ) : ℝ :=
  2 * centralEarlyFrozenOldPairs last * (90 / length) +
  ((centralEarlyPairIntervals last).map (centralEarlyFrozenCrossBlock last)).sum *
    centralEarlyNewMassEnvelope length / (centralEarlyFrozenThreshold last : ℝ) +
  min 1 (exp (centralLastPrimeMaxCharge last : ℝ) / 4603) * centralEarlyNewMassEnvelope length ^ 2 /
    (2 * (centralEarlyFrozenThreshold last : ℝ))

theorem centralEarlyOrderedPairSet_split (primes : Finset ℕ) (price : ℕ × ℕ → ℝ)
    (nonnegative : ∀ point, 0 ≤ price point) :
    let old := primes.filter (· ≤ 4603)
    let new := primes.filter (4603 < ·)
    (∑ p ∈ primes, ∑ s ∈ primes.filter (p < ·), price (p, s)) ≤
      (∑ p ∈ old, ∑ s ∈ old.filter (p < ·), price (p, s)) +
      (∑ p ∈ old, ∑ s ∈ new, price (p, s)) +
      (∑ p ∈ new, ∑ s ∈ new.filter (p < ·), price (p, s)) := by
  intro old new
  let blocks := [centralEarlyOrderedPairSet old old, old ×ˢ new, centralEarlyOrderedPairSet new new]
  have cover : ∀ pair ∈ centralEarlyOrderedPairSet primes primes,
      ∃ individual ∈ blocks, pair ∈ individual := by
    rintro ⟨p, s⟩ member
    obtain ⟨pair, order⟩ := mem_filter.mp member
    obtain ⟨pIn, sIn⟩ := mem_product.mp pair
    change p < s at order
    by_cases sOld : s ≤ 4603
    · exact ⟨centralEarlyOrderedPairSet old old, by simp [blocks],
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨pIn, order.le.trans sOld⟩,
          mem_filter.mpr ⟨sIn, sOld⟩⟩, order⟩⟩
    · have sNew : 4603 < s := lt_of_not_ge sOld
      by_cases pOld : p ≤ 4603
      · exact ⟨old ×ˢ new, by simp [blocks],
          mem_product.mpr ⟨mem_filter.mpr ⟨pIn, pOld⟩, mem_filter.mpr ⟨sIn, sNew⟩⟩⟩
      · exact ⟨centralEarlyOrderedPairSet new new, by simp [blocks],
          mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨pIn, lt_of_not_ge pOld⟩,
            mem_filter.mpr ⟨sIn, sNew⟩⟩, order⟩⟩
  have bounded := @centralEarly_nonnegative_sum_cover (Finset (ℕ × ℕ)) (ℕ × ℕ) _ blocks id
    price nonnegative (centralEarlyOrderedPairSet primes primes) cover
  simp only [blocks, id_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    centralEarlyOrderedPairSet_sum, Finset.sum_product, add_zero] at bounded
  linarith only [bounded]

/-- Three exhaustive predecessor classes recover the early frozen pair price. -/
theorem centralEarlyPairAggregate_le {length : ℝ} {last : ℕ} (height : 90 ≤ length)
    (lastLarge : 2 ≤ last) (thresholdPositive : 0 < (centralEarlyFrozenThreshold last : ℝ))
    (primes : Finset ℕ) (support : ∀ p ∈ primes, p.Prime ∧ last < p)
    (price : ℕ × ℕ → ℝ) (nonnegative : ∀ pair, 0 ≤ price pair)
    (rateNonnegative : ∀ left right : ℕ, 0 ≤ centralEarlyFrozenBoxRate last ∧
      0 ≤ centralEarlyFrozenCubeRate last right ∧ 0 ≤ centralEarlyFrozenHarmonicRate last left right)
    (harmonic : centralEarlyPairBlockHarmonic (primes.filter (4603 < ·)) ≤ centralEarlyNewMassEnvelope length)
    (frozen : ∀ box ∈ centralEarlyPairBoxes (centralEarlyPairIntervals last),
      ∀ p ∈ centralEarlyPairBlock box.1.1 box.1.2,
      ∀ s ∈ centralEarlyPairBlock box.2.1 box.2.2,
        price (p, s) ≤ (90 / length) * centralEarlyFrozenBoxRate last ∧
        price (p, s) ≤ (90 / length) * centralEarlyFrozenCubeRate last box.2.2 * ((s : ℝ)⁻¹)^3 ∧
        price (p, s) ≤ (90 / length) * centralEarlyFrozenHarmonicRate last box.1.2 box.2.2 *
          ((p : ℝ)⁻¹ * (s : ℝ)⁻¹))
    (crossed : ∀ p ∈ primes.filter (· ≤ 4603), ∀ s ∈ primes.filter (4603 < ·),
      price (p, s) ≤ min (exp (centralLastPrimeMaxCharge last : ℝ) / 4603^2)
        ((p : ℝ)⁻¹) * (s : ℝ)⁻¹ / (centralEarlyFrozenThreshold last : ℝ))
    (newPrice : ∀ p ∈ primes.filter (4603 < ·), ∀ s ∈ primes.filter (4603 < ·), p < s →
      price (p, s) ≤ min 1 (exp (centralLastPrimeMaxCharge last : ℝ) / 4603) *
        ((p : ℝ)⁻¹ * (s : ℝ)⁻¹) / (centralEarlyFrozenThreshold last : ℝ)) :
    (∑ p ∈ primes, ∑ s ∈ primes.filter (p < ·), price (p, s)) ≤ centralEarlyFrozenPairCost length last := by
  let old := primes.filter (· ≤ 4603)
  let new := primes.filter (4603 < ·)
  have heightPositive : 0 < length := (by norm_num : (0 : ℝ) < 90).trans_le height
  have oldSupport (p : ℕ) (member : p ∈ old) : p.Prime ∧ last < p ∧ p ≤ 4603 := by
    obtain ⟨physical, finite⟩ := mem_filter.mp member
    exact ⟨(support p physical).1, (support p physical).2, finite⟩
  have scaled (x y : ℝ) (bound : x ≤ (90 / length) * y) : (length / 90) * x ≤ y := by
    have mult := mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ length / 90)
    have identity : (length / 90) * ((90 / length) * y) = y := by field_simp [heightPositive.ne'] <;> ring
    simpa only [identity] using mult
  have oldPrice := centralEarlyFrozenOldSum_le lastLarge old oldSupport
    (fun pair => (length / 90) * price pair) (fun pair => mul_nonneg (by positivity) (nonnegative pair))
    rateNonnegative (fun box owned p first s second => by
      obtain ⟨b, c, h⟩ := frozen box owned p first s second
      exact ⟨scaled _ _ b, scaled _ _ (by simpa only [mul_assoc] using c),
        scaled _ _ (by simpa only [mul_assoc] using h)⟩)
  simp_rw [← Finset.mul_sum] at oldPrice
  have oldBound :
      (∑ p ∈ old, ∑ s ∈ old.filter (p < ·), price (p, s)) ≤
        2 * centralEarlyFrozenOldPairs last * (90 / length) := by
    have scaled := mul_le_mul_of_nonneg_left oldPrice (by positivity : 0 ≤ 90 / length)
    have identity (y : ℝ) : (90 / length) * (length / 90 * y) = y := by
      field_simp [heightPositive.ne'] <;> ring
    rw [identity] at scaled
    convert scaled using 1 <;> ring
  have cross := centralEarlyMixedPairSum_le lastLarge old new oldSupport price thresholdPositive harmonic crossed
  have newPairs := centralEarlyNewPairSum_le new price thresholdPositive
    (show 0 ≤ min 1 (exp (centralLastPrimeMaxCharge last : ℝ) / 4603) by
      exact le_min (by norm_num) (by positivity)) harmonic newPrice
  exact (centralEarlyOrderedPairSet_split primes price nonnegative).trans (by
    unfold centralEarlyFrozenPairCost
    linarith only [oldBound, cross, newPairs])

#print axioms centralEarlyPairAggregate_le

end
end UnifiedSievePilot
