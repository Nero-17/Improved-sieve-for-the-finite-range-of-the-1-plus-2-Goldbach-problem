import SprintLowSwitchedPrincipal
import ChenSections.MiddleRevisedCentralSelberg

namespace UnifiedSievePilot

open Finset Real ChenSections.MiddleRevised
open scoped Classical

noncomputable section

/-- The squarefree integer-indexed G₇ at the real radius embeds in the
current virtual square's actual set of prime supports. -/
theorem sprintTailGSeven_le_divisorMass (radius : ℝ) :
    upperSwitchSelbergDenominator 1 radius ≤
      switchedDivisorMass (switchedEligiblePrimes ⌊radius⌋₊) ⌊radius⌋₊ := by
  let oldIndices := upperSwitchSelbergIndices 1 radius
  let eligible := switchedEligiblePrimes ⌊radius⌋₊
  have factorsInj : Set.InjOn Nat.primeFactors oldIndices := by
    intro n nMem m mMem equal
    have nSquarefree := (mem_upperSwitchSelbergIndices.mp nMem).2.2.1
    have mSquarefree := (mem_upperSwitchSelbergIndices.mp mMem).2.2.1
    exact (Nat.prod_primeFactors_of_squarefree nSquarefree).symm.trans ((congrArg
      (fun factors : Finset ℕ => ∏ p ∈ factors, p) equal).trans
      (Nat.prod_primeFactors_of_squarefree mSquarefree))
  have imageSubset : oldIndices.image Nat.primeFactors ⊆ switchedDivisorIndices eligible ⌊radius⌋₊ := by
    intro factors member
    obtain ⟨n, nMember, rfl⟩ := mem_image.mp member
    have nFacts := mem_upperSwitchSelbergIndices.mp nMember
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr ?_, ?_⟩
    · intro p pMember
      have pFacts := upperSwitchSelbergIndex_primeFacts nMember pMember
      have lower : 11 ≤ p := by
        by_contra! small
        have notPrime : ∀ q ∈ Icc 8 10, ¬ Nat.Prime q := by decide +kernel
        exact notPrime p (mem_Icc.mpr ⟨pFacts.2.1, by omega⟩) pFacts.1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lower, Nat.le_floor pFacts.2.2.2⟩, pFacts.1⟩
    · rw [Nat.prod_primeFactors_of_squarefree nFacts.2.2.1]
      exact Nat.le_floor nFacts.2.1
  calc
    _ = ∑ factors ∈ oldIndices.image Nat.primeFactors, switchedDivisorWeight factors := by
      rw [Finset.sum_image factorsInj] <;> rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg imageSubset (fun factors member _ => by
      unfold switchedDivisorWeight
      apply prod_nonneg
      intro p pMember
      have inEligible := (mem_powerset.mp (mem_filter.mp member).1) pMember
      have pLower := (switchedEligiblePrimes_spec inEligible).1
      have aboveTwo : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
      exact div_nonneg zero_le_one (sub_nonneg.mpr aboveTwo))

/-- Uniform compensation from the exact restricted collision mass. -/
theorem sprintTailExactCollision_le {radius short : ℕ} (radiusPos : 0 < radius)
    (shortAboveThree : 3 < short) :
    sprintSwitchedExactCollision radius short ≤ (1 / (1 - 1 / ((short : ℝ) - 2))) ^ 2 := by
  let eligible := switchedEligiblePrimes radius
  let mass := switchedDivisorMass eligible radius
  let denominator := mass - switchedDivisorMass eligible (radius / short) / ((short : ℝ) - 2)
  have eligibleLarge p (hp : p ∈ eligible) : 2 < p :=
    (by decide : 2 < (11 : ℕ)).trans_le (switchedEligiblePrimes_spec hp).1
  have massPositive : 0 < mass := switchedDivisorMass_pos eligibleLarge radiusPos
  have denominatorPositive : 0 < denominator :=
    switchedCompensator_denominator_pos eligibleLarge radiusPos shortAboveThree
  have cut : (3 : ℝ) < short := by exact_mod_cast shortAboveThree
  have gapPositive : 0 < (short : ℝ) - 2 := by linarith only [cut]
  have fractionPositive : 0 < 1 - 1 / ((short : ℝ) - 2) :=
    sub_pos.mpr ((div_lt_one gapPositive).mpr (by linarith only [cut]))
  have reduced := switchedDivisorMass_mono eligibleLarge (Nat.div_le_self radius short)
  have paid := div_le_div_of_nonneg_right reduced gapPositive.le
  have larger : mass * (1 - 1 / ((short : ℝ) - 2)) ≤ denominator := by
    calc
      _ = mass - mass / ((short : ℝ) - 2) := by ring
      _ ≤ _ := sub_le_sub_left paid mass
  have ratio : mass / denominator ≤ 1 / (1 - 1 / ((short : ℝ) - 2)) := by
    apply (div_le_div_iff₀ denominatorPositive fractionPositive).mpr
    simpa only [one_mul] using larger
  change mass ^ 2 / denominator ^ 2 ≤ _
  rw [← div_pow]
  exact pow_le_pow_left₀ (div_nonneg massPositive.le denominatorPositive.le) ratio 2

#print axioms sprintTailGSeven_le_divisorMass
#print axioms sprintTailExactCollision_le

end

end UnifiedSievePilot
