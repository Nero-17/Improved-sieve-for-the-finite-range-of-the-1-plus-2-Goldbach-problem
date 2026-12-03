import SprintTailDistributionMass
import SprintTailTerminalAPBound

namespace UnifiedSievePilot

open Finset Real
open scoped Classical BigOperators

/-- All physically possible optional children of a last-tested prime. -/
def tailLastPrimeChildren (r : ℕ) : Finset ℕ :=
  (range r).filter fun p => 11 ≤ p ∧ p.Prime

/-- The rational tabulated denominator equals the actual strict-cutoff
principal product at the integer last prime. -/
theorem tail_lastPrimeDensityProduct_real (r : ℕ) :
    (tailLastPrimeDensityProduct r : ℝ) = ordinaryPrimeVolumeBefore (r : ℝ) := by
  unfold tailLastPrimeDensityProduct ordinaryPrimeVolumeBefore
  simp only [Nat.ceil_natCast, Rat.cast_prod, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  congr 1
  ext p
  simp only [mem_filter, mem_range, Nat.cast_lt]
  constructor
  · rintro ⟨before, above, prime⟩
    exact ⟨by omega, above, prime, before⟩
  · rintro ⟨bound, above, prime, before⟩
    exact ⟨before, above, prime⟩

theorem tail_lastPrimeLabel_real (r : ℕ) :
    (tailLastPrimeLabel r : ℝ) = 3 * 0.7397 / (0.9987 * ordinaryPrimeVolumeBefore (r : ℝ)) := by
  unfold tailLastPrimeLabel
  push_cast
  rw [tail_lastPrimeDensityProduct_real]

/-- The exact rational optional-child coefficient is the physical absolute
Fourier mass for the full child set. -/
theorem tail_lastPrimeHarmonicWeight_real {r : ℕ} (prime : r.Prime) (large : 11 ≤ r) :
    (tailLastPrimeHarmonicWeight r : ℝ) = sprintTailTerminalChildMass (tailLastPrimeChildren r) := by
  let children := tailLastPrimeChildren r
  have outside (p : ℕ) (hp : p ∈ ({2, 3, 5, 7, r} : Finset ℕ)) : p ∉ children := by
    intro hc
    simp only [tailLastPrimeChildren, mem_filter, mem_range, children] at hc
    simp only [mem_insert, mem_singleton] at hp
    omega
  have split : (range (r + 1)).filter Nat.Prime = children ∪ {2, 3, 5, 7, r} := by
    ext p
    simp only [mem_union, tailLastPrimeChildren, children, mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨bound, primality⟩
      by_cases atEnd : p = r
      · simp [atEnd]
      by_cases above : 11 ≤ p
      · exact Or.inl ⟨by omega, above, primality⟩
      right
      have pBound : p < 11 := by omega
      interval_cases p <;> norm_num at primality <;> norm_num
    · rintro (⟨bound, _, primality⟩ | small)
      · exact ⟨by omega, primality⟩
      · rcases small with rfl | rfl | rfl | rfl | rfl <;> norm_num [prime] <;> omega
  have disjoint : Disjoint children ({2, 3, 5, 7, r} : Finset ℕ) :=
    disjoint_left.mpr (fun p hp hs => outside p hs hp)
  have smallCount : ({2, 3, 5, 7, r} : Finset ℕ).card = 5 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem] <;> simp <;> omega
  have wholeCard : (((range (r + 1)).filter Nat.Prime).card : ℝ) = (children.card : ℝ) + 5 := by
    rw [split, card_union_of_disjoint disjoint, smallCount]; norm_num
  let density := ∑ p ∈ children, ordinaryPrimeDensity p
  have overlap : (∑ p ∈ children, (1 - ordinaryPrimeDensity p)) = (children.card : ℝ) - density := by
    simp [density, sum_sub_distrib]
  have massIdentity : |1 - density| + ((children.card : ℝ) - density) =
      1 + (children.card : ℝ) - 2 * min 1 density := by
    rcases le_or_gt density 1 with lo | hi
    · rw [min_eq_right lo, abs_of_nonneg (sub_nonneg.mpr lo)]; ring
    · rw [min_eq_left hi.le, abs_of_neg (sub_neg.mpr hi)]; ring
  unfold tailLastPrimeHarmonicWeight sprintTailTerminalChildMass sprintTailTerminalChildConstant
  push_cast
  change (((range (r + 1)).filter Nat.Prime).card : ℝ) - 4 - 2 * min 1 density =
    |1 - density| + ∑ p ∈ children, (1 - ordinaryPrimeDensity p)
  rw [wholeCard, overlap, massIdentity]
  ring

#print axioms tail_lastPrimeLabel_real
#print axioms tail_lastPrimeHarmonicWeight_real

end UnifiedSievePilot
