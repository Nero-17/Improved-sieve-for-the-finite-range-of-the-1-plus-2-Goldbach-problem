import OrdinaryPilotPrunedGRH

namespace UnifiedSievePilot

open Finset Real ChenSections ChenSections.SectionFour ChenSections.SectionFourProgression
open scoped Classical

noncomputable section

/-- The quadratic Mangoldt column on the actual inputs surviving a set of deleted bases. -/
def ordinaryPrunedCharacterSum (N modulus : ℕ) (bases : Finset ℕ)
    (χ : DirichletCharacter ℂ modulus) : ℂ :=
  ∑ n ∈ (range N).filter (fun n => n.Coprime N ∧ ∀ p ∈ bases, ¬p ∣ n),
    (ordinaryMangoldtWeight N n : ℂ) * χ (n : ZMod modulus)

theorem ordinaryPrunedCharacterSum_eq (N modulus : ℕ) (bases : Finset ℕ)
    (χ : DirichletCharacter ℂ modulus) :
    ordinaryPrunedCharacterSum N modulus bases χ = prunedQuadraticColumn N modulus bases χ := by
  simp [ordinaryPrunedCharacterSum, prunedQuadraticColumn, prunedColumn,
    ordinaryMangoldtWeight, ChenSections.LowerOrdinaryProof.mangoldtWeight]

/-- Appendix A.9 for the deleted bases of any low-range row. -/
theorem ordinaryPrunedCharacterSum_bound [GeneralizedRiemannHypothesis] {N modulus : ℕ}
    [NeZero modulus] (left : 42.83 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 112)
    (level : log (modulus : ℝ) ≤ 120) (bases : Finset ℕ)
    (basesPrime : ∀ p ∈ bases, p.Prime) (basesCount : bases.card ≤ 25001)
    (χ : DirichletCharacter ℂ modulus) :
    ‖ordinaryPrunedCharacterSum N modulus bases χ - (if χ = 1 then (N : ℂ) / 6 else 0)‖ ≤
      sqrt (N : ℝ) * ((50 / 193) * log (χ.conductor : ℝ) + (if χ = 1 then (3 / 5 : ℝ) else 0)) := by
  have bound := ordinaryShapePrunedQuadratic_individual (N := N) χ bases basesPrime basesCount left right level
  by_cases principal : χ = 1
  · simpa only [ordinaryPrunedCharacterSum_eq, ite_eq_left principal] using bound
  · simpa only [ordinaryPrunedCharacterSum_eq, ite_eq_right principal] using bound

/-- The analytic modulus cutoff follows from an upper bound for the marked
progression multiplier and for the product of the actual support. -/
theorem ordinaryDivisorModulus_log_le {modulus multiplier : ℕ} (support : Finset ℕ)
    {multiplierLevel supportLevel : ℝ} (modulusPositive : 0 < modulus)
    (divides : modulus ∣ multiplier * ∏ p ∈ support, p)
    (multiplierPositive : 0 < multiplier) (supportPositive : ∀ p ∈ support, 0 < p)
    (multiplierUpper : (multiplier : ℝ) ≤ exp multiplierLevel)
    (supportUpper : (∏ p ∈ support, (p : ℝ)) ≤ exp supportLevel) :
    log (modulus : ℝ) ≤ multiplierLevel + supportLevel := by
  have productPositive : 0 < multiplier * ∏ p ∈ support, p :=
    Nat.mul_pos multiplierPositive (prod_pos supportPositive)
  have realBound : (modulus : ℝ) ≤ (multiplier : ℝ) * ∏ p ∈ support, (p : ℝ) := by
    have casted : (modulus : ℝ) ≤ ((multiplier * ∏ p ∈ support, p : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd productPositive divides
    simpa only [Nat.cast_mul, Nat.cast_prod] using casted
  rw [← log_exp (multiplierLevel + supportLevel)]
  apply log_le_log (Nat.cast_pos.mpr modulusPositive)
  rw [exp_add]
  exact realBound.trans (mul_le_mul multiplierUpper supportUpper
    (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (exp_pos _).le)

#print axioms ordinaryPrunedCharacterSum_bound
#print axioms ordinaryDivisorModulus_log_le

end

end UnifiedSievePilot
