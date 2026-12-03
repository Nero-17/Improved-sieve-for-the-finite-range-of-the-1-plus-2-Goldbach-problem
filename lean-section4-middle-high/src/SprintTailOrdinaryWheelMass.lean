import SprintTailOrdinaryWheel
import SprintTailOrdinaryWheelBounds

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

private theorem one_sub_product_le {factors : Finset ℕ} {value : ℕ → ℝ}
    (bounds : ∀ p ∈ factors, 0 ≤ value p ∧ value p ≤ 1) :
    1 - (∏ p ∈ factors, value p) ≤ ∑ p ∈ factors, (1 - value p) := by
  induction factors using Finset.induction_on with
  | empty => simp
  | insert p remaining absent previous =>
    have tailBounds (q : ℕ) (member : q ∈ remaining) := bounds q (mem_insert_of_mem member)
    have tailUpper : (∏ q ∈ remaining, value q) ≤ 1 := by
      simpa using (prod_le_prod₀ (s := remaining) (g := fun _ => (1 : ℝ))
        (fun q member => (tailBounds q member).1) (fun q member => (tailBounds q member).2))
    have head := bounds p (mem_insert_self _ _)
    rw [prod_insert absent, sum_insert absent]
    calc
      _ = (1 - value p) * (∏ q ∈ remaining, value q) + (1 - ∏ q ∈ remaining, value q) := by ring
      _ ≤ _ := add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr head.2) tailUpper) (previous tailBounds)

theorem sprintOrdinarySquareFactor_gap {m : ℕ} (squarefree : Squarefree m)
    (large : ∀ p ∈ m.primeFactors, 5 < p) :
    (m : ℝ) - sprintChordSquareFactor m ≤ 2 * ∑ p ∈ m.primeFactors, ((m / p : ℕ) : ℝ) := by
  have mPositive : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero squarefree.ne_zero)
  have pLarge (p : ℕ) (member : p ∈ m.primeFactors) : (5 : ℝ) < p := by exact_mod_cast large p member
  have each (p : ℕ) (member : p ∈ m.primeFactors) :
      0 ≤ 1 - 2 / (p : ℝ) ∧ 1 - 2 / (p : ℝ) ≤ 1 := by
    have positive : (0 : ℝ) < p := by linarith only [pLarge p member]
    exact ⟨sub_nonneg.mpr ((div_le_one positive).mpr (by linarith only [pLarge p member])),
      sub_le_self _ (div_nonneg (by norm_num) positive.le)⟩
  have normalized : (∏ p ∈ m.primeFactors, (1 - 2 / (p : ℝ))) = sprintChordSquareFactor m / m := by
    calc
      _ = ∏ p ∈ m.primeFactors, ((p : ℝ) - 2) / p := by
        apply prod_congr rfl
        intro p member
        field_simp [show (p : ℝ) ≠ 0 by linarith only [pLarge p member]]
      _ = _ := by
        rw [prod_div_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree squarefree]
        rfl
  have relative := one_sub_product_le each
  rw [normalized] at relative
  have scaled := mul_le_mul_of_nonneg_left relative mPositive.le
  calc
    _ = (m : ℝ) * (1 - sprintChordSquareFactor m / m) := by field_simp [mPositive.ne']
    _ ≤ _ := scaled.trans_eq (by
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro p member
      have pPositive : (0 : ℝ) < p := by linarith only [pLarge p member]
      have quotient : ((m / p : ℕ) : ℝ) * (p : ℝ) = m := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors member)
      field_simp [pPositive.ne']
      linarith only [quotient])

private def wheelMassPrimes (radius : ℝ) : Finset ℕ :=
  (range (⌊radius⌋₊ + 1)).filter fun p => p.Prime ∧ 5 < p

private theorem small_prime_dvd_thirty : ∀ p : Fin 6, p.val.Prime → p.val ∣ 30 := by
  decide +kernel

/-- The late-radius wheel bound on the first Selberg moment. Composite
squarefree indices and all admissible tail prime divisors are included. -/
theorem sprintTailOrdinarySquareWheel_mass {radius ceiling : ℝ} (large : 1000000 ≤ radius) :
    (∑ m ∈ sprintChordSquareSupport radius ceiling,
      sprintChordSquareCoefficient radius m * sprintChordSquareFactor m) / radius ≤ 0.150175 := by
  let support := sprintChordSquareSupport radius ceiling
  let primes := wheelMassPrimes radius
  let weight (m : ℕ) := sprintChordSquareFactor m
  have radiusPositive : 0 < radius := by linarith only [large]
  have supportBelow (m : ℕ) (member : m ∈ support) : (m : ℝ) ≤ radius :=
    (Nat.le_floor_iff radiusPositive.le).mp (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp member).1))
  have included : support ⊆ sprintTailWheelThirty radius := by
    intro m member
    exact mem_filter.mpr ⟨(mem_filter.mp member).1, (mem_filter.mp member).2.2.1⟩
  have primeLarge (p : ℕ) (member : p ∈ primes) : p.Prime ∧ 5 < p := (mem_filter.mp member).2
  have primeBelow (p : ℕ) (member : p ∈ primes) : (p : ℝ) ≤ radius :=
    (Nat.le_floor_iff radiusPositive.le).mp (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp member).1))
  have primeSupport {m : ℕ} (member : m ∈ support) : m.primeFactors ⊆ primes := by
    intro p factor
    obtain ⟨prime, divides, nonzero⟩ := Nat.mem_primeFactors.mp factor
    have data := (mem_filter.mp member).2
    have largeP : 5 < p := by
      by_contra! small
      have dividesHead : p ∣ 30 := small_prime_dvd_thirty ⟨p, by omega⟩ prime
      have contradiction := Nat.dvd_gcd divides dividesHead
      rw [data.2.1.gcd_eq_one] at contradiction
      exact prime.not_dvd_one contradiction
    have belowIndex : p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) divides
    have below : (p : ℝ) ≤ radius := (Nat.cast_le.mpr belowIndex).trans (supportBelow m member)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor below)), prime, largeP⟩
  have first : (∑ m ∈ support, (radius - (m : ℝ))) ≤ (2 / 15) * radius ^ 2 + 8 * radius :=
    (sum_le_sum_of_subset_of_nonneg included (fun m member _ => sub_nonneg.mpr
      ((Nat.le_floor_iff radiusPositive.le).mp (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp member).1))))).trans
      (sprintTailWheelThirty_moments radiusPositive.le).1
  have eachPrime (p : ℕ) (pMem : p ∈ primes) :
      (∑ m ∈ support.filter (fun m => p ∈ m.primeFactors), ((m / p : ℕ) : ℝ)) ≤
        (2 / 15) * (radius / p)^2 + 12 * (radius / p) + 240 := by
    let multiple := support.filter (fun m => p ∈ m.primeFactors)
    let quotient (m : ℕ) := m / p
    have positive : (0 : ℝ) < p := Nat.cast_pos.mpr (primeLarge p pMem).1.pos
    have multiply (m : ℕ) (member : m ∈ multiple) : quotient m * p = m :=
      Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (mem_filter.mp member).2)
    have injection : Set.InjOn quotient multiple := by
      intro m mMem n nMem same
      rw [← multiply m mMem, ← multiply n nMem, same]
    have subset : multiple.image quotient ⊆ sprintTailWheelThirty (radius / p) := by
      intro n nMem
      obtain ⟨m, mMem, rfl⟩ := mem_image.mp nMem
      have mSupport := (mem_filter.mp mMem).1
      have below := (le_div_iff₀ positive).mpr (show ((quotient m : ℕ) : ℝ) * p ≤ radius from by
        have equation : ((quotient m : ℕ) : ℝ) * (p : ℝ) = m := by exact_mod_cast multiply m mMem
        rw [equation]
        exact supportBelow m mSupport)
      have divisor : quotient m ∣ m := ⟨p, (multiply m mMem).symm⟩
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor below)),
        (mem_filter.mp mSupport).2.2.1.coprime_dvd_left divisor⟩
    change (∑ m ∈ multiple, (quotient m : ℝ)) ≤ _
    calc
      _ = ∑ n ∈ multiple.image quotient, (n : ℝ) := by rw [sum_image injection]
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.cast_nonneg _)).trans
        (sprintTailWheelThirty_moments (div_nonneg radiusPositive.le positive.le)).2
  have second : (∑ m ∈ support, ∑ p ∈ m.primeFactors, ((m / p : ℕ) : ℝ)) ≤
      (2 / 15) * radius ^ 2 * (∑ p ∈ primes, (1 : ℝ) / (p : ℝ)^2) +
        12 * radius * (∑ p ∈ primes, (1 : ℝ) / (p : ℝ)) + 240 * (primes.card : ℝ) := by
    calc
      _ = ∑ p ∈ primes, ∑ m ∈ support.filter (fun m => p ∈ m.primeFactors), ((m / p : ℕ) : ℝ) := by
        simp only [sum_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro m member
        rw [← sum_filter]
        congr 1
        ext p
        simp only [mem_filter]
        exact ⟨fun factor => ⟨primeSupport member factor, factor⟩, fun both => both.2⟩
      _ ≤ ∑ p ∈ primes, ((2 / 15) * (radius / (p : ℝ)) ^ 2 + 12 * (radius / (p : ℝ)) + 240) :=
        sum_le_sum eachPrime
      _ = _ := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
        rw [mul_comm (240 : ℝ)]
        congr 1
        congr 1
        · exact sum_congr rfl (fun _ _ => by ring)
        · exact sum_congr rfl (fun _ _ => by ring)
  have mass : (∑ m ∈ support, sprintChordSquareCoefficient radius m * weight m) ≤
      ((2 / 15) * radius ^ 2 + 8 * radius +
        2 * ((2 / 15) * radius ^ 2 * (∑ p ∈ primes, (1 : ℝ) / (p : ℝ)^2) +
          12 * radius * (∑ p ∈ primes, (1 : ℝ) / (p : ℝ)) + 240 * (primes.card : ℝ))) / radius := by
    calc
      _ = (∑ m ∈ support, (radius - weight m)) / radius := by
        rw [sum_div]
        apply sum_congr rfl
        intro m member
        have positive := sprintChordSquareFactor_pos (mem_filter.mp member).2.2.1
        unfold sprintChordSquareCoefficient weight
        field_simp [radiusPositive.ne', positive.ne']
        <;> ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ radiusPositive.le
        have point (m : ℕ) (member : m ∈ support) : radius - weight m ≤
            (radius - (m : ℝ)) + 2 * ∑ p ∈ m.primeFactors, ((m / p : ℕ) : ℝ) := by
          have gap := sprintOrdinarySquareFactor_gap (mem_filter.mp member).2.1
            (fun p pMem => (primeLarge p (primeSupport member pMem)).2)
          linarith only [gap]
        have bound := sum_le_sum point
        rw [sum_add_distrib, ← mul_sum] at bound
        exact bound.trans (add_le_add first (mul_le_mul_of_nonneg_left second (by norm_num)))
  have square := sprintTail_primeInverseSquare_le primeLarge
  have harmonic := (sprintTail_primeHarmonic_le (by linarith only [large])
    (fun p pMem => ⟨(primeLarge p pMem).1, primeBelow p pMem⟩)).trans
      (add_le_add_right (sprintTail_log_le_radius_tangent radiusPositive) 1)
  have cardinal : (primes.card : ℝ) ≤ radius + 1 := by
    have raw : primes.card ≤ ⌊radius⌋₊ + 1 := by
      simpa [primes, wheelMassPrimes] using card_filter_le (s := range (⌊radius⌋₊ + 1))
        (fun p : ℕ => p.Prime ∧ 5 < p)
    exact (show (primes.card : ℝ) ≤ (⌊radius⌋₊ : ℝ) + 1 by exact_mod_cast raw).trans
      (add_le_add_left (Nat.floor_le radiusPositive.le) 1)
  change _ / radius ≤ _
  apply (div_le_iff₀ radiusPositive).mpr
  refine mass.trans ?_
  apply (div_le_iff₀ radiusPositive).mpr
  have squareCost := mul_le_mul_of_nonneg_left square (show 0 ≤ (2 / 15 : ℝ) * radius^2 by positivity)
  have harmonicCost := mul_le_mul_of_nonneg_left harmonic (show 0 ≤ 12 * radius by positivity)
  have cardinalCost := mul_le_mul_of_nonneg_left cardinal (show (0 : ℝ) ≤ 240 by norm_num)
  have radiusSquare := mul_le_mul_of_nonneg_right large radiusPositive.le
  nlinarith only [squareCost, harmonicCost, cardinalCost, radiusSquare, large]

#print axioms sprintTailOrdinarySquareWheel_mass

end

end UnifiedSievePilot
