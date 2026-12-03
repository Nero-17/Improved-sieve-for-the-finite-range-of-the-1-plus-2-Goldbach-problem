import SwitchedScoreProjection
import OrdinaryNormalization
import SwitchedCharacterProjection

namespace UnifiedSievePilot

open Finset ChenSections.PrimitiveCharacters
open scoped Classical

noncomputable section

def switchedActiveHead (N : ℕ) : Finset ℕ :=
  ordinaryHeadPrimes.filter (fun p => ¬p ∣ N)

private theorem switchedActiveHead_volume (N : ℕ) :
    ordinaryHeadVolume N =
      ∏ p ∈ switchedActiveHead N, (1 - 1 / ((p : ℝ) - 1)) := by
  unfold ordinaryHeadVolume switchedActiveHead
  exact density_product_eq_filter N ordinaryHeadPrimes
    (fun p member => ((mem_ordinaryHeadPrimes_iff p).mp member).1)

private theorem switchedHeadIndicator_eq_product (N complement : ℕ) :
    switchedHeadIndicator N complement =
      ∏ p ∈ switchedActiveHead N, if p ∣ complement then (0 : ℝ) else 1 := by
  have condition : (∀ p ∈ switchedActiveHead N, ¬p ∣ complement) ↔
      ∀ p ∈ ({3, 5, 7} : Finset ℕ), ¬p ∣ N → ¬p ∣ complement := by
    simp only [switchedActiveHead, ordinaryHeadPrimes, mem_filter, and_imp]
  unfold switchedHeadIndicator
  by_cases survives : ∀ p ∈ switchedActiveHead N, ¬p ∣ complement
  · rw [ite_eq_left (condition.mp survives)]
    symm
    exact prod_eq_one fun p member => ite_eq_right (survives p member)
  · rw [ite_eq_right (fun claim => survives (condition.mpr claim))]
    push Not at survives
    obtain ⟨p, member, divides⟩ := survives
    exact (prod_eq_zero (f := fun p : ℕ => if p ∣ complement then (0 : ℝ) else 1)
      member (ite_eq_left divides)).symm

private theorem switchedHead_local {N input p : ℕ} (large : 2 < p) (unit : ¬p ∣ input) :
    (if p ∣ N - input then (0 : ℝ) else 1) =
      (1 - 1 / ((p : ℝ) - 1)) * (1 + (1 / ((p : ℝ) - 2)) * switchedCenteredFactor N input p) := by
  have realLarge : (2 : ℝ) < p := by exact_mod_cast large
  have first : (p : ℝ) - 1 ≠ 0 := by linarith
  have second : (p : ℝ) - 2 ≠ 0 := by linarith
  by_cases hit : p ∣ N - input <;> simp only [switchedCenteredFactor, unit, hit, ite_true, ite_false] <;>
    field_simp [first, second] <;> ring

/-- The exact head survival at 3, 5 and 7 factors out its actual Euler
volume. Every remaining term is a product of active centered coordinates. -/
theorem switchedHeadIndicator_eq_packets {N input : ℕ}
    (unit : ∀ p ∈ switchedActiveHead N, ¬p ∣ input) :
    switchedHeadIndicator N (N - input) =
      ordinaryHeadVolume N *
        ∑ active ∈ (switchedActiveHead N).powerset, switchedDivisorWeight active *
          ∏ p ∈ active, switchedCenteredFactor N input p := by
  rw [switchedHeadIndicator_eq_product, switchedActiveHead_volume]
  have factors :
      (∏ p ∈ switchedActiveHead N, if p ∣ N - input then (0 : ℝ) else 1) =
        ∏ p ∈ switchedActiveHead N, (1 - 1 / ((p : ℝ) - 1)) *
          ((1 / ((p : ℝ) - 2)) * switchedCenteredFactor N input p + 1) := by
    apply prod_congr rfl
    intro p member
    have large := ((mem_ordinaryHeadPrimes_iff p).mp (mem_filter.mp member).1).1
    rw [switchedHead_local large (unit p member), add_comm (1 : ℝ)]
  rw [factors, Finset.prod_mul_distrib, Finset.prod_add]
  congr 1
  apply sum_congr rfl
  intro active _
  rw [prod_const_one, mul_one, Finset.prod_mul_distrib, switchedDivisorWeight]

theorem switchedHead_tail_disjoint {N radius : ℕ} :
    Disjoint (switchedActiveHead N) (switchedEligiblePrimes radius) := by
  rw [Finset.disjoint_left]
  intro p head tail
  have headUpper := ((mem_ordinaryHeadPrimes_iff p).mp (mem_filter.mp head).1).2.1
  have tailLower := (switchedEligiblePrimes_spec tail).1
  omega

theorem switchedHeadIndicator_eq_primitive {N input : ℕ}
    (ordered : input ≤ N) (unit : ∀ p ∈ switchedActiveHead N, ¬p ∣ input) :
    (switchedHeadIndicator N (N - input) : ℂ) =
      (ordinaryHeadVolume N : ℂ) *
        ∑ active ∈ (switchedActiveHead N).powerset, (switchedDivisorWeight active : ℂ) *
          (-1 : ℂ) ^ active.card *
          ∑ χ ∈ primitiveFamily (∏ p ∈ active, p), star (χ N) * χ input := by
  rw [switchedHeadIndicator_eq_packets unit, Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  apply sum_congr rfl
  intro active member
  have prime (p : ℕ) (hp : p ∈ active) : p.Prime :=
    ((mem_ordinaryHeadPrimes_iff p).mp (mem_filter.mp ((mem_powerset.mp member) hp)).1).2.2
  have unitN (p : ℕ) (hp : p ∈ active) : ¬p ∣ N :=
    (mem_filter.mp ((mem_powerset.mp member) hp)).2
  rw [Complex.ofReal_mul, switchedCenteredProduct_eq_primitive active ordered prime unitN, mul_assoc]

#print axioms switchedHeadIndicator_eq_packets
#print axioms switchedHeadIndicator_eq_primitive

end

end UnifiedSievePilot
