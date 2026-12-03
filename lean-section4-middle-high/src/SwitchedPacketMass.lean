import SwitchedPairCharacters

namespace UnifiedSievePilot

open Finset
open scoped Classical BigOperators

noncomputable section

theorem switchedWeight_cancel (primes : Finset ℕ)
    (large : ∀ p ∈ primes, 2 < p) :
    switchedDivisorWeight primes * (∏ p ∈ primes, ((p : ℝ) - 2)) = 1 := by
  unfold switchedDivisorWeight
  rw [← Finset.prod_mul_distrib]
  calc
    _ = ∏ _p ∈ primes, (1 : ℝ) := by
      apply prod_congr rfl
      intro p member
      have asReal : (2 : ℝ) < p := by exact_mod_cast large p member
      exact div_mul_cancel₀ 1 (sub_ne_zero.mpr asReal.ne')
    _ = _ := by simp

private theorem switchedWeight_selected (primes : Finset ℕ)
    (large : ∀ p ∈ primes, 2 < p) :
    switchedDivisorWeight primes ^ 2 * (∏ p ∈ primes, ((p : ℝ) - 3)) *
      (∏ p ∈ primes, ((p : ℝ) - 2)) = ∏ p ∈ primes, (((p : ℝ) - 3) / ((p : ℝ) - 2)) := by
  calc
    _ = (switchedDivisorWeight primes * (∏ p ∈ primes, ((p : ℝ) - 2))) *
        ((∏ p ∈ primes, ((p : ℝ) - 3)) * switchedDivisorWeight primes) := by ring
    _ = _ := by
      rw [switchedWeight_cancel primes large, one_mul, switchedDivisorWeight, ← Finset.prod_mul_distrib]
      exact prod_congr rfl (fun p _ => by ring)

/-- After the primitive character count has been paid, the two exclusive
factors cancel. The common principal and selected factors have exactly
the masses used in the positive four-coordinate convolution. -/
theorem switchedPacket_mass_product (first second selected : Finset ℕ)
    (selectedCommon : selected ⊆ first ∩ second) (large : ∀ p ∈ first ∪ second, 2 < p) :
    let principal := (first ∩ second) \ selected
    let firstOnly := first \ second
    let secondOnly := second \ first
    let active := selected ∪ (firstOnly ∪ secondOnly)
    switchedDivisorWeight first * switchedDivisorWeight second *
      (∏ p ∈ principal, ((p : ℝ) - 2)) * (∏ p ∈ selected, ((p : ℝ) - 3)) *
      (∏ p ∈ active, ((p : ℝ) - 2)) =
      switchedDivisorWeight principal * ∏ p ∈ selected, (((p : ℝ) - 3) / ((p : ℝ) - 2)) := by
  intro principal firstOnly secondOnly active
  have coverFirst : (first ∩ second) ∪ firstOnly = first := by
    ext p
    by_cases left : p ∈ first <;> by_cases right : p ∈ second <;> simp [firstOnly, left, right]
  have coverSecond : (first ∩ second) ∪ secondOnly = second := by
    ext p
    by_cases left : p ∈ first <;> by_cases right : p ∈ second <;> simp [secondOnly, left, right]
  have headFirst : Disjoint (first ∩ second) firstOnly := by
    rw [Finset.disjoint_left]
    intro p firstBoth firstDiff
    exact (mem_sdiff.mp firstDiff).2 (mem_inter.mp firstBoth).2
  have headSecond : Disjoint (first ∩ second) secondOnly := by
    rw [Finset.disjoint_left]
    intro p firstBoth secondDiff
    exact (mem_sdiff.mp secondDiff).2 (mem_inter.mp firstBoth).1
  have exclusive : Disjoint firstOnly secondOnly := by
    rw [Finset.disjoint_left]
    intro p firstDiff secondDiff
    exact (mem_sdiff.mp firstDiff).2 (mem_sdiff.mp secondDiff).1
  have headSplit : principal ∪ selected = first ∩ second := sdiff_union_of_subset selectedCommon
  have headDisjoint : Disjoint principal selected := by
    rw [Finset.disjoint_left]
    intro p member inside
    exact (mem_sdiff.mp member).2 inside
  have activeDisjoint : Disjoint selected (firstOnly ∪ secondOnly) := by
    exact (Finset.disjoint_union_right.mpr ⟨headFirst, headSecond⟩).mono_left selectedCommon
  have firstWeight :
      switchedDivisorWeight first =
        switchedDivisorWeight principal * switchedDivisorWeight selected * switchedDivisorWeight firstOnly := by
    unfold switchedDivisorWeight
    rw [← coverFirst, prod_union headFirst, ← headSplit, prod_union headDisjoint]
  have secondWeight :
      switchedDivisorWeight second =
        switchedDivisorWeight principal * switchedDivisorWeight selected * switchedDivisorWeight secondOnly := by
    unfold switchedDivisorWeight
    rw [← coverSecond, prod_union headSecond, ← headSplit, prod_union headDisjoint]
  have activeWeight :
      (∏ p ∈ active, ((p : ℝ) - 2)) =
        (∏ p ∈ selected, ((p : ℝ) - 2)) *
          ((∏ p ∈ firstOnly, ((p : ℝ) - 2)) * ∏ p ∈ secondOnly, ((p : ℝ) - 2)) := by
    change (∏ p ∈ selected ∪ (firstOnly ∪ secondOnly), ((p : ℝ) - 2)) = _
    rw [prod_union activeDisjoint, prod_union exclusive]
  have principalCancel := switchedWeight_cancel principal fun p member =>
    large p (mem_union_left _ (mem_inter.mp (mem_sdiff.mp member).1).1)
  have selectedCancel := switchedWeight_selected selected fun p member =>
    large p (mem_union_left _ (mem_inter.mp (selectedCommon member)).1)
  have firstCancel := switchedWeight_cancel firstOnly fun p member =>
    large p (mem_union_left _ (mem_sdiff.mp member).1)
  have secondCancel := switchedWeight_cancel secondOnly fun p member =>
    large p (mem_union_right _ (mem_sdiff.mp member).1)
  rw [firstWeight, secondWeight, activeWeight]
  calc
    _ = switchedDivisorWeight principal *
        (switchedDivisorWeight principal * (∏ p ∈ principal, ((p : ℝ) - 2))) *
        (switchedDivisorWeight selected ^ 2 * (∏ p ∈ selected, ((p : ℝ) - 3)) *
          (∏ p ∈ selected, ((p : ℝ) - 2))) *
        (switchedDivisorWeight firstOnly * (∏ p ∈ firstOnly, ((p : ℝ) - 2))) *
        (switchedDivisorWeight secondOnly * (∏ p ∈ secondOnly, ((p : ℝ) - 2))) := by ring
    _ = _ := by rw [principalCancel, selectedCancel, firstCancel, secondCancel]; ring

#print axioms switchedPacket_mass_product

end

end UnifiedSievePilot
