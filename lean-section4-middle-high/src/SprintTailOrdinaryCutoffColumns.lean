import SprintTailOrdinaryCutoffMass

namespace UnifiedSievePilot

open Real Finset
open scoped Classical

noncomputable section

def sprintTailOrdinaryAboveCutoffPrimes (radius ceiling : ℝ) : Finset ℕ :=
  (range (⌊radius⌋₊ + 1)).filter fun p => p.Prime ∧ ceiling < (p : ℝ)

private theorem cutoff_squareQuotient {radius : ℝ} {index p : ℕ} (radiusPositive : 0 < radius)
    (prime : p.Prime) (member : index ∈ sprintChordSquareSupport radius radius) (factor : p ∈ index.primeFactors) :
    index / p ∈ sprintChordSquareSupport (radius / p) (radius / p) ∧
      (1 : ℝ) / sprintChordSquareFactor index =
        (1 / ((p : ℝ) - 2)) * (1 / sprintChordSquareFactor (index / p)) := by
  obtain ⟨inRange, squarefree, coprime, _⟩ := mem_filter.mp member
  let quotient := index / p
  have divides : p ∣ index := Nat.dvd_of_mem_primeFactors factor
  have product : p * quotient = index := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel divides)
  have squarefreeProduct : Squarefree (p * quotient) := by simpa only [product] using squarefree
  have coprimeQuotient : p.Coprime quotient := Nat.coprime_of_squarefree_mul squarefreeProduct
  have quotientSquarefree := ((Nat.squarefree_mul coprimeQuotient).mp squarefreeProduct).2
  have quotientDivides : quotient ∣ index := ⟨p, product.symm.trans (Nat.mul_comm _ _)⟩
  have indexBound : (index : ℝ) ≤ radius := (Nat.le_floor_iff radiusPositive.le).mp
    (Nat.lt_succ_iff.mp (mem_range.mp inRange))
  have quotientBound : (quotient : ℝ) ≤ radius / p := (le_div_iff₀ (Nat.cast_pos.mpr prime.pos)).mpr
    (by rw [mul_comm, ← Nat.cast_mul, product]; exact indexBound)
  refine ⟨sprintTailOrdinarySquareSupport_of_bound quotientSquarefree (coprime.coprime_dvd_left quotientDivides) quotientBound, ?_⟩
  have fresh : p ∉ quotient.primeFactors := fun belongs =>
    (prime.coprime_iff_not_dvd.mp coprimeQuotient) (Nat.dvd_of_mem_primeFactors belongs)
  have factorization : sprintChordSquareFactor index = ((p : ℝ) - 2) * sprintChordSquareFactor quotient := by
    unfold sprintChordSquareFactor
    rw [← product, Nat.primeFactors_mul prime.ne_zero quotientSquarefree.ne_zero,
      prime.primeFactors, singleton_union, prod_insert fresh]
  rw [factorization]
  simp only [one_div, mul_inv_rev, mul_comm]
  rfl

set_option maxHeartbeats 1000000 in
/-- Every omitted squarefree index is covered by choosing one prime above
the cutoff. Enlarging the resulting positive quotient classes gives the
outer prime columns used in the two-interval cutoff estimate. -/
theorem sprintTailOrdinaryOmittedSquareMass_le_primeColumns {radius ceiling : ℝ}
    (radiusPositive : 0 < radius) (ceilingLower : 7 ≤ ceiling) :
    sprintTailOrdinaryOmittedSquareMass radius ceiling ≤
      ∑ p ∈ sprintTailOrdinaryAboveCutoffPrimes radius ceiling,
        (1 / ((p : ℝ) - 2)) * ∑ index ∈ sprintChordSquareSupport (radius / p) (radius / p),
          1 / sprintChordSquareFactor index := by
  let omitted := sprintChordSquareSupport radius radius \ sprintChordSquareSupport radius ceiling
  let primes := sprintTailOrdinaryAboveCutoffPrimes radius ceiling
  let weight (index : ℕ) := (1 : ℝ) / sprintChordSquareFactor index
  have weightNonnegative (index : ℕ) (member : index ∈ omitted) : 0 ≤ weight index :=
    div_nonneg zero_le_one (sprintChordSquareFactor_pos (mem_filter.mp (mem_sdiff.mp member).1).2.2.1).le
  have covered (index : ℕ) (member : index ∈ omitted) : ∃ p ∈ primes, p ∈ index.primeFactors := by
    obtain ⟨yes, no⟩ := mem_sdiff.mp member
    obtain ⟨inRange, squarefree, coprime, primeBound⟩ := mem_filter.mp yes
    have beyond : ∃ p ∈ index.primeFactors, ceiling < (p : ℝ) := by
      by_contra! all
      exact no (mem_filter.mpr ⟨inRange, squarefree, coprime, all⟩)
    obtain ⟨p, factor, large⟩ := beyond
    exact ⟨p, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (primeBound p factor))),
      Nat.prime_of_mem_primeFactors factor, large⟩, factor⟩
  calc
    _ ≤ ∑ index ∈ omitted, ∑ p ∈ primes, if p ∈ index.primeFactors then weight index else 0 := by
      apply sum_le_sum
      intro index member
      obtain ⟨p, pMem, factor⟩ := covered index member
      simpa only [if_pos factor] using (single_le_sum (s := primes)
        (f := fun p => if p ∈ index.primeFactors then weight index else 0)
        (fun q _ => by split <;> simp_all [weightNonnegative index member]) pMem)
    _ = ∑ p ∈ primes, ∑ index ∈ omitted.filter (fun index => p ∈ index.primeFactors), weight index := by
      simp only [sum_filter]
      exact sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro p member
      have pData := (mem_filter.mp member).2
      have pPositive : (0 : ℝ) < (p : ℝ) - 2 := by linarith only [ceilingLower, pData.2]
      let multiples := omitted.filter (fun index => p ∈ index.primeFactors)
      let quotient (index : ℕ) := index / p
      have mapped (index : ℕ) (belongs : index ∈ multiples) := cutoff_squareQuotient radiusPositive pData.1
        (mem_sdiff.mp (mem_filter.mp belongs).1).1 (mem_filter.mp belongs).2
      have inclusion : multiples.image quotient ⊆ sprintChordSquareSupport (radius / p) (radius / p) := by
        intro q belongs
        obtain ⟨index, indexMem, rfl⟩ := mem_image.mp belongs
        exact (mapped index indexMem).1
      have injection : Set.InjOn quotient multiples := by
        intro i iMem j jMem equal
        have iProduct : quotient i * p = i := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (mem_filter.mp iMem).2)
        have jProduct : quotient j * p = j := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (mem_filter.mp jMem).2)
        rw [← iProduct, ← jProduct, equal]
      calc
        _ = (1 / ((p : ℝ) - 2)) * (∑ index ∈ multiples, weight (quotient index)) := by
          rw [mul_sum]
          exact sum_congr rfl (fun index belongs => (mapped index belongs).2)
        _ = (1 / ((p : ℝ) - 2)) * (∑ index ∈ multiples.image quotient, weight index) := by
          rw [sum_image injection]
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg inclusion (fun index belongs _ =>
          div_nonneg zero_le_one (sprintChordSquareFactor_pos (mem_filter.mp belongs).2.2.1).le))
          (div_nonneg zero_le_one pPositive.le)

#print axioms sprintTailOrdinaryOmittedSquareMass_le_primeColumns

end

end UnifiedSievePilot
