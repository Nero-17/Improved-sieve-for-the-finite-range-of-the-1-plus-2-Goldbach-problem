import SprintCentralOrdinaryGroupConvex
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Finset Real
open scoped BigOperators

open private tailLastPrimeCertificate from SprintTailDistributionMass

noncomputable section

private theorem centralLast_densityStep_mem {p q : ℕ}
    (member : p ∈ (range q).filter (fun p => 2 < p ∧ p.Prime)) :
    (0 : ℚ) < 1 - 1 / ((p : ℚ) - 1) := by
  have large : (2 : ℚ) < p := by exact_mod_cast (mem_filter.mp member).2.1
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

private theorem centralLast_densityStep_positive (p : ℕ) : 0 < tailLastPrimeDensityProduct p :=
  prod_pos (fun _ member => centralLast_densityStep_mem member)

private theorem centralLast_densityStep_advance {p : ℕ} (large : 2 < p) (prime : p.Prime) :
    tailLastPrimeDensityProduct (p + 1) = (1 - centralLastPrimeDensity p) * tailLastPrimeDensityProduct p := by
  unfold tailLastPrimeDensityProduct centralLastPrimeDensity
  have advance : range (p + 1) = insert p (range p) := by
    ext q
    simp only [mem_range, mem_insert]
    omega
  rw [advance, filter_insert]
  have absent : p ∉ (range p).filter (fun p => 2 < p ∧ p.Prime) := fun member =>
    (lt_irrefl p) (mem_range.mp (mem_filter.mp member).1)
  simp [large, prime, prod_insert absent]

private theorem centralLast_densityStep_antitone : Antitone tailLastPrimeDensityProduct := by
  intro start stop ordered
  have subset : (range start).filter (fun p => 2 < p ∧ p.Prime) ⊆
      (range stop).filter (fun p => 2 < p ∧ p.Prime) := by
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hp).1).trans_le ordered),
      (mem_filter.mp hp).2⟩
  apply prod_le_prod_of_subset_of_le_one₀ subset (fun _ hp => (centralLast_densityStep_mem hp).le)
  intro p hp _
  have lower : (2 : ℚ) < p := by exact_mod_cast (mem_filter.mp hp).2.1
  have nonnegative : (0 : ℚ) ≤ 1 / ((p : ℚ) - 1) := div_nonneg (by norm_num) (by linarith)
  linarith only [nonnegative]

private theorem centralLast_charge_rewrite {p : ℕ} (large : 2 < p) (prime : p.Prime) :
    centralLastPrimeMaxCharge p = (3 * 0.7397) / (0.9987 * tailLastPrimeDensityProduct (p + 1)) := by
  unfold centralLastPrimeMaxCharge tailLastPrimeLabel
  rw [div_div, centralLast_densityStep_advance large prime]
  congr 1
  ring

theorem centralLast_charge_monotone {first last : ℕ} (firstPrime : first.Prime)
    (lastPrime : last.Prime) (firstLarge : 2 < first) (ordered : first ≤ last) :
    centralLastPrimeMaxCharge first ≤ centralLastPrimeMaxCharge last := by
  rw [centralLast_charge_rewrite firstLarge firstPrime,
    centralLast_charge_rewrite (firstLarge.trans_le ordered) lastPrime]
  exact div_le_div_of_nonneg_left (by norm_num)
    (mul_pos (by norm_num) (centralLast_densityStep_positive _))
    (mul_le_mul_of_nonneg_left (centralLast_densityStep_antitone (Nat.succ_le_succ ordered)) (by norm_num))

theorem centralLast_reciprocal_monotone : Monotone tailLastPrimeReciprocalPrefix := by
  intro first last ordered
  unfold tailLastPrimeReciprocalPrefix
  apply sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ ordered))
  intro p _ _
  split <;> positivity

theorem centralLast_group_physical {group : Fin 3} {p : ℕ} (member : p ∈ centralLastPrimeGroup group) :
    p.Prime ∧ 11 ≤ p ∧ p < 252 ∧ centralLastPrimeGroupLeft group ≤ p ∧ p ≤ centralLastPrimeGroupRight group := by
  obtain ⟨inner, left, right⟩ := mem_filter.mp member
  obtain ⟨bounded, large, prime⟩ := mem_filter.mp inner
  exact ⟨prime, large, mem_range.mp bounded, left, right⟩

set_option maxRecDepth 16000 in
theorem centralLast_group_charge_coordinates {group : Fin 3} {p : ℕ} (member : p ∈ centralLastPrimeGroup group) :
    (centralLastPrimeMaxCharge p : ℝ) ∈ Set.Icc
      (centralLastPrimeMaxCharge (centralLastPrimeGroupLeft group) : ℝ)
      (centralLastPrimeMaxCharge (centralLastPrimeGroupRight group) : ℝ) := by
  obtain ⟨prime, large, _, left, right⟩ := centralLast_group_physical member
  have endpoints : (centralLastPrimeGroupLeft group).Prime ∧ 2 < centralLastPrimeGroupLeft group ∧
      (centralLastPrimeGroupRight group).Prime := by fin_cases group <;> decide
  exact ⟨Rat.cast_le.mpr (centralLast_charge_monotone endpoints.1 prime endpoints.2.1 left),
    Rat.cast_le.mpr (centralLast_charge_monotone prime endpoints.2.2 (by omega) right)⟩

theorem centralLast_group_reciprocal_coordinates {group : Fin 3} {p : ℕ} (member : p ∈ centralLastPrimeGroup group) :
    (tailLastPrimeReciprocalPrefix p : ℝ) ∈ Set.Icc
      (tailLastPrimeReciprocalPrefix (centralLastPrimeGroupLeft group) : ℝ)
      (tailLastPrimeReciprocalPrefix (centralLastPrimeGroupRight group) : ℝ) := by
  obtain ⟨_, _, _, left, right⟩ := centralLast_group_physical member
  exact ⟨Rat.cast_le.mpr (centralLast_reciprocal_monotone left),
    Rat.cast_le.mpr (centralLast_reciprocal_monotone right)⟩

theorem centralLast_group_mass_nonnegative {group : Fin 3} {p : ℕ} (member : p ∈ centralLastPrimeGroup group) :
    0 ≤ centralLastPrimeAveragedMass p := by
  obtain ⟨_, large, bounded, _, _⟩ := centralLast_group_physical member
  have weight : (0 : ℝ) ≤ tailLastPrimeHarmonicWeight p :=
    Rat.cast_nonneg.mpr (tailLastPrimeCertificate ⟨p, bounded⟩ (mem_filter.mp member).1).1
  have chargePositive : (0 : ℝ) < tailLastPrimeLabel p := by
    apply Rat.cast_pos.mpr
    unfold tailLastPrimeLabel
    exact div_pos (by norm_num) (mul_pos (by norm_num) (centralLast_densityStep_positive _))
  have densityPositive : (0 : ℝ) < centralLastPrimeDensity p := by
    apply Rat.cast_pos.mpr
    unfold centralLastPrimeDensity
    have largeReal : (11 : ℚ) ≤ p := by exact_mod_cast large
    exact div_pos (by norm_num) (by linarith)
  have product : (0 : ℝ) ≤ (tailLastPrimeLabel p * centralLastPrimeDensity p : ℚ) := by
    rw [Rat.cast_mul]
    exact mul_nonneg chargePositive.le densityPositive.le
  have exponential : exp (-((tailLastPrimeLabel p * centralLastPrimeDensity p : ℚ) : ℝ)) ≤ 1 := by
    rw [← exp_zero]
    exact exp_le_exp.mpr (neg_nonpos.mpr product)
  unfold centralLastPrimeAveragedMass
  exact div_nonneg (mul_nonneg (mul_nonneg weight (exp_pos _).le) (sub_nonneg.mpr exponential)) product

#print axioms centralLast_group_charge_coordinates
#print axioms centralLast_group_reciprocal_coordinates
#print axioms centralLast_group_mass_nonnegative

end
end UnifiedSievePilot
