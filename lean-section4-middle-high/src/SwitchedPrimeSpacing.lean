import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace UnifiedSievePilot

open Finset Real

/-- A half-gap adjacent to the right endpoint charges at most the gain in the
square root over a full gap. -/
private theorem switchedSpacing_halfGap_le {a halfGap : ℝ} (aPos : 0 < a)
    (halfGapNonnegative : 0 ≤ halfGap) :
    halfGap / √(a + 2 * halfGap) ≤ √(a + 2 * halfGap) - √a := by
  have upperPositive : 0 < a + 2 * halfGap := by linarith
  have upperRootPositive := Real.sqrt_pos.2 upperPositive
  have rootOrdering : √a ≤ √(a + 2 * halfGap) := Real.sqrt_le_sqrt (by linarith)
  have product : (√(a + 2 * halfGap) - √a) * (√(a + 2 * halfGap) + √a) = 2 * halfGap := by
    nlinarith [Real.sq_sqrt aPos.le, Real.sq_sqrt upperPositive.le]
  have comp := mul_le_mul_of_nonneg_left
    (show √(a + 2 * halfGap) + √a ≤ 2 * √(a + 2 * halfGap) by linarith)
    (sub_nonneg.mpr rootOrdering)
  apply (div_le_iff₀ upperRootPositive).mpr
  nlinarith

/-- The complete progression of admissible larger partners may be charged by
one endpoint difference. This handles every positive odd conductor modulus
once odd prime pairs are embedded into progression steps of size `2m`. -/
theorem switchedSpacing_progression_le {p m : ℝ} (pPositive : 0 < p) (mNonnegative : 0 ≤ m)
    (steps : ℕ) :
    (∑ j ∈ range steps, m / √(p + 2 * m * (j + 1 : ℕ))) ≤ √(p + 2 * m * steps) - √p := by
  let root (j : ℕ) := √(p + 2 * m * j)
  calc
    _ ≤ ∑ j ∈ range steps, (root (j + 1) - root j) := by
      apply Finset.sum_le_sum
      intro j _
      have positive : 0 < p + 2 * m * (j : ℝ) :=
        add_pos_of_pos_of_nonneg pPositive (by positivity)
      have bound := switchedSpacing_halfGap_le positive mNonnegative
      have endpoint : p + 2 * m * (j : ℝ) + 2 * m = p + 2 * m * (j + 1 : ℕ) := by
        push_cast
        ring
      rwa [endpoint] at bound
    _ = _ := by rw [Finset.sum_range_sub]; simp [root]

/-- For two ordered odd primes in one class modulo an odd conductor, the
conductor and parity together supply a full step of twice the conductor. -/
theorem switchedOddDifference_doubleDvd {p q conductor : ℕ} (ordering : p ≤ q)
    (oddP : Odd p) (oddQ : Odd q) (oddConductor : Odd conductor)
    (sameClass : conductor ∣ q - p) : 2 * conductor ∣ q - p := by
  obtain ⟨pPart, pIdentity⟩ := oddP
  obtain ⟨qPart, qIdentity⟩ := oddQ
  obtain ⟨conductorPart, conductorIdentity⟩ := oddConductor
  obtain ⟨step, identity⟩ := sameClass
  have diffEven : (q - p) % 2 = 0 := by omega
  have conductorMod : conductor % 2 = 1 := by omega
  rw [identity, Nat.mul_mod, conductorMod, one_mul, Nat.mod_mod] at diffEven
  have exactStep : step = 2 * (step / 2) := by omega
  refine ⟨step / 2, ?_⟩
  calc
    _ = conductor * step := identity
    _ = conductor * (2 * (step / 2)) := congrArg (conductor * ·) exactStep
    _ = _ := by ring

/-- Sum the partners of one short odd prime over the actual supported residue
class, with the exact weight used in the prime-spacing estimate. -/
theorem switchedSpacing_partners_le {p conductor upper : ℕ} (partners : Finset ℕ)
    (pPositive : 0 < p) (conductorPositive : 0 < conductor) (pBelow : p ≤ upper)
    (support : ∀ q ∈ partners, p < q ∧ q ≤ upper ∧ 2 * conductor ∣ q - p) :
    (∑ q ∈ partners, (conductor : ℝ) / √(q : ℝ)) ≤ √(upper : ℝ) - √(p : ℝ) := by
  let steps := (upper - p) / (2 * conductor)
  let point (j : ℕ) := p + 2 * conductor * (j + 1)
  have modulusPositive : 0 < 2 * conductor := by omega
  have pointInjective : Function.Injective point := by
    intro j k equality
    by_contra distinct
    rcases lt_or_gt_of_ne distinct with ordered | ordered
    · have scaled := Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ ordered) modulusPositive
      change p + 2 * conductor * (j + 1) = p + 2 * conductor * (k + 1) at equality
      change 2 * conductor * (j + 1) < 2 * conductor * (k + 1) at scaled
      exact scaled.ne (Nat.add_left_cancel equality)
    · have scaled := Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ ordered) modulusPositive
      change p + 2 * conductor * (j + 1) = p + 2 * conductor * (k + 1) at equality
      change 2 * conductor * (k + 1) < 2 * conductor * (j + 1) at scaled
      exact scaled.ne' (Nat.add_left_cancel equality)
  have included : partners ⊆ (range steps).image point := by
    intro q member
    obtain ⟨larger, smaller, step, identity⟩ := support q member
    have stepPositive : 0 < step := by
      by_contra h
      have : step = 0 := by omega
      simp [this] at identity
      omega
    have stepSupport : step ≤ steps := by
      dsimp [steps]
      apply (Nat.le_div_iff_mul_le modulusPositive).mpr
      rw [Nat.mul_comm step, ← identity]
      omega
    refine Finset.mem_image.mpr ⟨step - 1, Finset.mem_range.mpr (by omega), ?_⟩
    have stepEq : step - 1 + 1 = step := by omega
    dsimp [point]
    rw [stepEq, ← identity]
    omega
  have weighted : (∑ q ∈ partners, (conductor : ℝ) / √(q : ℝ)) ≤
      ∑ q ∈ (range steps).image point, (conductor : ℝ) / √(q : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg included (fun q _ _ => by positivity)
  rw [Finset.sum_image (fun _ _ _ _ equality => pointInjective equality)] at weighted
  have elastic := switchedSpacing_progression_le
    (p := (p : ℝ)) (m := (conductor : ℝ)) (by exact_mod_cast pPositive) (by positivity) steps
  have top : p + 2 * conductor * steps ≤ upper := by
    have truncation := Nat.div_mul_le_self (upper - p) (2 * conductor)
    change steps * (2 * conductor) ≤ upper - p at truncation
    rw [Nat.mul_comm steps] at truncation
    omega
  have topReal : (p : ℝ) + 2 * (conductor : ℝ) * (steps : ℝ) ≤ (upper : ℝ) := by exact_mod_cast top
  calc
    _ ≤ ∑ x ∈ Finset.range steps, (conductor : ℝ) / √(point x : ℝ) := weighted
    _ ≤ √((p : ℝ) + 2 * (conductor : ℝ) * (steps : ℝ)) - √(p : ℝ) := by
      simpa only [point, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using elastic
    _ ≤ _ := sub_le_sub_right (Real.sqrt_le_sqrt topReal) _

/-- The exact off-diagonal reciprocal-root sum on a window of distinct odd
prime inputs is at most twice its one-prime endpoint sum. The chosen
congruence condition is the one in the two-column character identity. -/
theorem switchedSpacing_shortPairSum_le {upper conductor : ℕ} (inputs : Finset ℕ)
    (conductorOdd : Odd conductor)
    (inputSupport : ∀ p ∈ inputs, 0 < p ∧ Odd p ∧ p ≤ upper) :
    (conductor : ℝ) * (∑ p ∈ inputs, ∑ q ∈ inputs,
      if p ≠ q ∧ (conductor : ℤ) ∣ (q : ℤ) - p then 1 / √(p : ℝ) * (1 / √(q : ℝ)) else 0) ≤
    2 * ∑ p ∈ inputs, (√((upper : ℝ) / p) - 1) := by
  classical
  let ordered (p q : ℕ) : Prop := p < q ∧ (conductor : ℤ) ∣ (q : ℤ) - p
  let term (p q : ℕ) : ℝ := if ordered p q then 1 / √(p : ℝ) * (1 / √(q : ℝ)) else 0
  have conductorPositive : 0 < conductor := by obtain ⟨a, identity⟩ := conductorOdd; omega
  have sameResidue (p q : ℕ) : (conductor : ℤ) ∣ (q : ℤ) - p ↔ (conductor : ℤ) ∣ (p : ℤ) - q := by
    rw [← dvd_neg, neg_sub]
  have exactPair (p q : ℕ) :
      (if p ≠ q ∧ (conductor : ℤ) ∣ (q : ℤ) - p then 1 / √(p : ℝ) * (1 / √(q : ℝ)) else 0) =
        term p q + term q p := by
    rcases lt_trichotomy p q with below | equal | above
    · simp [term, ordered, below, below.ne, not_lt_of_ge below.le]
    · simp [term, ordered, equal]
    · simp [term, ordered, above, above.ne', not_lt_of_ge above.le, sameResidue p q, mul_comm]
  have exchange : (∑ p ∈ inputs, ∑ q ∈ inputs, term q p) = ∑ p ∈ inputs, ∑ q ∈ inputs, term p q :=
    Finset.sum_comm
  have pairSum : (∑ p ∈ inputs, ∑ q ∈ inputs,
      if p ≠ q ∧ (conductor : ℤ) ∣ (q : ℤ) - p then 1 / √(p : ℝ) * (1 / √(q : ℝ)) else 0) =
        2 * ∑ p ∈ inputs, ∑ q ∈ inputs, term p q := by
    simp only [exactPair, Finset.sum_add_distrib, exchange, two_mul]
  have oneRow (p : ℕ) (pMember : p ∈ inputs) :
      (conductor : ℝ) * (∑ q ∈ inputs, term p q) ≤ √((upper : ℝ) / p) - 1 := by
    obtain ⟨positive, odd, below⟩ := inputSupport p pMember
    let partners := inputs.filter (ordered p)
    have support (q : ℕ) (qMember : q ∈ partners) : p < q ∧ q ≤ upper ∧ 2 * conductor ∣ q - p := by
      obtain ⟨qInput, after, residue⟩ := Finset.mem_filter.mp qMember
      obtain ⟨_, qOdd, qBelow⟩ := inputSupport q qInput
      have integerDivisibility : (conductor : ℤ) ∣ ((q - p : ℕ) : ℤ) := by
        simpa only [Nat.cast_sub after.le] using residue
      have naturalDivisibility : conductor ∣ q - p := by exact_mod_cast integerDivisibility
      exact ⟨after, qBelow, switchedOddDifference_doubleDvd after.le odd qOdd conductorOdd naturalDivisibility⟩
    have priced := switchedSpacing_partners_le partners positive conductorPositive below support
    have rootPositive : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast positive)
    calc
      _ = (∑ q ∈ partners, (conductor : ℝ) / √(q : ℝ)) / √(p : ℝ) := by
        simp only [term, ← Finset.sum_filter, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun q _ => by ring
      _ ≤ (√(upper : ℝ) - √(p : ℝ)) / √(p : ℝ) := div_le_div_of_nonneg_right priced rootPositive.le
      _ = _ := by rw [Real.sqrt_div (by positivity), sub_div, div_self rootPositive.ne']
  rw [pairSum]
  calc
    _ = 2 * ∑ p ∈ inputs, (conductor : ℝ) * ∑ q ∈ inputs, term p q := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum oneRow) (by norm_num)

#print axioms switchedSpacing_progression_le
#print axioms switchedOddDifference_doubleDvd
#print axioms switchedSpacing_partners_le
#print axioms switchedSpacing_shortPairSum_le

end UnifiedSievePilot
