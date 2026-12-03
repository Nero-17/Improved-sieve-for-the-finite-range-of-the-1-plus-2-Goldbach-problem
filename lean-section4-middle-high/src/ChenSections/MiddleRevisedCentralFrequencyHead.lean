import ChenSections.MiddleRevisedCentralSelbergProjection

namespace ChenSections.MiddleRevised

open Finset
open scoped BigOperators

noncomputable section

/-- The fixed head factor whose full characters are averaged in a conductor group. -/
def commonFrequencyHeadModulus (selected : Finset ℕ) : ℕ := ∏ p ∈ selected, p

/-- The normalized mixture of the principal and full character measures on the head. -/
def commonFrequencyHeadWeight (N : ℕ) (selected : Finset ℕ) : ℝ :=
  ∏ p ∈ upperSwitchSelbergHeadPrimes,
    if p ∈ selected then
      if p ∣ N then 0 else (2 * upperSwitchSelbergSurvival p)⁻¹
    else
      if p ∣ N then 1 / 2 else 1 - (2 * upperSwitchSelbergSurvival p)⁻¹

private theorem commonFrequency_head_powerset : upperSwitchSelbergHeadPrimes.powerset =
    ({∅, {3}, {5}, {7}, {3, 5}, {3, 7}, {5, 7}, {3, 5, 7}} : Finset (Finset ℕ)) := by decide

theorem commonFrequency_head_modulus_dvd {selected : Finset ℕ}
    (member : selected ∈ upperSwitchSelbergHeadPrimes.powerset) : commonFrequencyHeadModulus selected ∣ 105 := by
  rw [commonFrequency_head_powerset] at member
  simp only [mem_insert, mem_singleton] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [commonFrequencyHeadModulus, Finset.prod_insert]

theorem commonFrequency_head_modulus_pos {selected : Finset ℕ}
    (member : selected ∈ upperSwitchSelbergHeadPrimes.powerset) : 0 < commonFrequencyHeadModulus selected := by
  by_contra! nonpositive
  have zero : commonFrequencyHeadModulus selected = 0 := Nat.eq_zero_of_le_zero nonpositive
  have divides := commonFrequency_head_modulus_dvd member
  rw [zero] at divides
  norm_num at divides

theorem commonFrequency_head_weight_nonneg (N : ℕ) (selected : Finset ℕ) : 0 ≤ commonFrequencyHeadWeight N selected := by
  unfold commonFrequencyHeadWeight
  apply Finset.prod_nonneg
  intro p member
  have possibilities : p = 3 ∨ p = 5 ∨ p = 7 := by simpa [upperSwitchSelbergHeadPrimes] using member
  rcases possibilities with rfl | rfl | rfl <;> split_ifs <;> norm_num [upperSwitchSelbergSurvival]

/-- The two head moments needed to combine the short constant and length terms. -/
theorem commonFrequency_head_weight_moments (N : ℕ) :
    (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset, commonFrequencyHeadWeight N selected) ≤ 1 ∧
    (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset, commonFrequencyHeadWeight N selected) *
      (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
        commonFrequencyHeadWeight N selected / (commonFrequencyHeadModulus selected : ℝ)) ≤ 17 / 225 := by
  rw [commonFrequency_head_powerset]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  by_cases three : 3 ∣ N <;> by_cases five : 5 ∣ N <;> by_cases seven : 7 ∣ N <;>
    norm_num [commonFrequencyHeadWeight, commonFrequencyHeadModulus, upperSwitchSelbergHeadPrimes,
      upperSwitchSelbergSurvival, three, five, seven, Finset.sum_insert, Finset.prod_insert]

#print axioms commonFrequency_head_modulus_dvd
#print axioms commonFrequency_head_weight_moments

end

end ChenSections.MiddleRevised
