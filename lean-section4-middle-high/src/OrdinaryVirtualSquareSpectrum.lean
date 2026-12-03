import OrdinaryVirtualSquare
import OrdinaryHighSquarePrice

namespace UnifiedSievePilot

noncomputable section

/-- In the true virtual square the constant remains the full principal
coefficient. Only the single and double primitive supports are restricted. -/
theorem ordinaryMarkedVirtualSquare_coefficients (primes omitted : Finset ℕ) (included : omitted ⊆ primes)
    (radius : ℝ) (hit : ℕ → Prop) :
    let active := primes \ omitted
    let constant := 1 - 1 / radius
    let weight := ordinarySquarePrimeWeight radius
    let centered := fun p => ordinaryCentered p (hit p)
    ordinaryMarkedVirtualSquare primes omitted radius hit =
      (ordinarySquarePrincipal primes constant weight +
        (∑ p ∈ active, ordinarySquareLinear constant (weight p) p * centered p) +
        ∑ p ∈ active, ∑ q ∈ active.erase p, (weight p * centered p) * (weight q * centered q)) /
        (constant + ∑ p ∈ primes, weight p) ^ 2 := by
  dsimp only
  let active := primes \ omitted
  let constant := 1 - 1 / radius
  let weight := ordinarySquarePrimeWeight radius
  let centered := fun p => ordinaryCentered p (hit p)
  let variance := fun p : ℕ => ((p : ℝ) - 2) * weight p ^ 2
  change (ordinaryMarkedSquareNumerator active radius hit + ∑ p ∈ omitted, variance p) /
    ((constant + ∑ p ∈ primes, weight p) ^ 2) = _
  rw [ordinaryMarkedSquare_coefficients]
  dsimp only
  congr 1
  change ordinarySquarePrincipal active constant weight +
      (∑ p ∈ active, ordinarySquareLinear constant (weight p) p * centered p) +
      (∑ p ∈ active, ∑ q ∈ active.erase p, (weight p * centered p) * (weight q * centered q)) +
      (∑ p ∈ omitted, variance p) = _
  have principal : ordinarySquarePrincipal active constant weight + (∑ p ∈ omitted, variance p) =
      ordinarySquarePrincipal primes constant weight := by
    unfold ordinarySquarePrincipal
    change constant ^ 2 + (∑ p ∈ active, variance p) + (∑ p ∈ omitted, variance p) =
      constant ^ 2 + ∑ p ∈ primes, variance p
    rw [add_assoc, Finset.sum_sdiff included]
  rw [← principal]
  ring

/-- Removing primitive supports leaves the original full constant term and
can only decrease the two gross nonnegative conductor moments. -/
theorem ordinaryMarkedVirtualSquare_moments_le (primes omitted : Finset ℕ) {radius : ℝ}
    (within : ∀ p ∈ primes, 5 ≤ p ∧ (p : ℝ) ≤ radius) :
    let active := primes \ omitted
    let constant := 1 - 1 / radius
    let weight := ordinarySquarePrimeWeight radius
    let linear := fun p => ordinarySquareLinear constant (weight p) p
    let principal := ordinarySquarePrincipal primes constant weight
    ordinarySquareGrossMass active principal linear weight ≤ ordinarySquareGrossMass primes principal linear weight ∧
      ordinarySquareGrossLog active linear weight ≤ ordinarySquareGrossLog primes linear weight := by
  dsimp only
  let active := primes \ omitted
  let constant := 1 - 1 / radius
  let weight := ordinarySquarePrimeWeight radius
  let linear := fun p => ordinarySquareLinear constant (weight p) p
  have support : active ⊆ primes := Finset.sdiff_subset
  have coefficient (p : ℕ) (member : p ∈ primes) : 0 ≤ (p : ℝ) - 2 := by
    have large : (5 : ℝ) ≤ p := by exact_mod_cast (within p member).1
    linarith only [large]
  have logarithm (p : ℕ) (member : p ∈ primes) : 0 ≤ Real.log (p : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by decide : 1 ≤ 5).trans (within p member).1
  have weightNonnegative (p : ℕ) (member : p ∈ primes) : 0 ≤ weight p :=
    ordinarySquarePrimeWeight_nonneg ((by decide : 2 < 5).trans_le (within p member).1) (within p member).2
  have linearNonnegative (p : ℕ) (member : p ∈ primes) : 0 ≤ linear p :=
    ordinarySquareLinear_nonneg (within p member).1 (within p member).2
  have crossNonnegative (p q : ℕ) (pMember : p ∈ primes) (qMember : q ∈ primes) :
      0 ≤ ((p : ℝ) - 2) * ((q : ℝ) - 2) * weight p * weight q :=
    mul_nonneg (mul_nonneg (mul_nonneg (coefficient p pMember) (coefficient q qMember)) (weightNonnegative p pMember))
      (weightNonnegative q qMember)
  have cross {entry : ℕ → ℕ → ℝ} (nonnegative : ∀ p ∈ primes, ∀ q ∈ primes, 0 ≤ entry p q) :
      (∑ p ∈ active, ∑ q ∈ active.erase p, entry p q) ≤ ∑ p ∈ primes, ∑ q ∈ primes.erase p, entry p q := by
    calc
      _ ≤ ∑ p ∈ active, ∑ q ∈ primes.erase p, entry p q := by
        apply Finset.sum_le_sum
        intro p pMember
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase p support)
        exact fun q qMember _ => nonnegative p (support pMember) q (Finset.mem_of_mem_erase qMember)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg support (fun p pMember _ =>
        Finset.sum_nonneg fun q qMember => nonnegative p pMember q (Finset.mem_of_mem_erase qMember))
  constructor
  · unfold ordinarySquareGrossMass
    exact add_le_add (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg support
      (fun p member _ => mul_nonneg (coefficient p member) (linearNonnegative p member))))
      (cross (fun p pMember q qMember => crossNonnegative p q pMember qMember))
  · unfold ordinarySquareGrossLog
    exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg support (fun p member _ =>
      mul_nonneg (mul_nonneg (coefficient p member) (linearNonnegative p member)) (logarithm p member)))
      (cross (fun p pMember q qMember => mul_nonneg (crossNonnegative p q pMember qMember)
        (add_nonneg (logarithm p pMember) (logarithm q qMember))))

#print axioms ordinaryMarkedVirtualSquare_coefficients
#print axioms ordinaryMarkedVirtualSquare_moments_le

end

end UnifiedSievePilot
