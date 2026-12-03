import OrdinaryTerminalPrunedColumns
import PilotOrdinaryShapeProgression

namespace UnifiedSievePilot

open Finset Real ChenSections ChenSections.SectionFour ChenSections.SectionFourProgression
open scoped Classical

noncomputable section

set_option linter.concreteInstances false

private theorem ordinaryPilotPrimeBound_exp : (79 : ℝ) ≤ exp (9 / 2) := by
  have expBase : (2.7 : ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have expHalf : (1.5 : ℝ) ≤ exp (1 / 2) := by linarith only [add_one_le_exp (1 / 2)]
  calc
    _ ≤ (2.7 : ℝ)^4 * 1.5 := by norm_num
    _ ≤ (exp 1)^4 * exp (1 / 2) :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) expBase 4) expHalf (by norm_num) (by positivity)
    _ = _ := by rw [← exp_nat_mul, ← exp_add]; congr 1; norm_num

private theorem ordinaryPilotPruningSupport_product_le {support : Finset ℕ}
    (within : support ⊆ ordinaryPilotPruningBases) :
    (∏ p ∈ support, (p : ℝ)) ≤ exp 99 := by
  have count := (Finset.card_le_card within).trans_eq ordinaryPilotPruningBases_card
  calc
    _ ≤ ∏ _p ∈ support, exp (9 / 2 : ℝ) := by
      apply prod_le_prod₀ (fun p _ => Nat.cast_nonneg p)
      intro p member
      have index := mem_range.mp (mem_filter.mp (within member)).1
      exact (show (p : ℝ) ≤ 79 by exact_mod_cast (show p ≤ 79 by omega)).trans ordinaryPilotPrimeBound_exp
    _ = exp ((support.card : ℝ) * (9 / 2)) := by rw [prod_const, exp_nat_mul]
    _ ≤ _ := exp_le_exp.mpr (by
      have bound : (support.card : ℝ) ≤ 22 := by exact_mod_cast count
      linarith only [bound])

/-- Every progression whose modulus divides the marked cutoff times a
product of distinct physical sieve generators is inside Appendix A.9. -/
theorem ordinaryPilotPrunedDivisorModulus_log_le {N mark modulus : ℕ}
    (right : log (N : ℝ) ≤ 4667 / 100) (positive : 0 < modulus)
    (markUpper : (mark : ℝ) ≤ exp ((65 / 192) * log (N : ℝ))) (support : Finset ℕ)
    (within : support ⊆ ordinaryPilotPruningBases) (divides : modulus ∣ mark * ∏ p ∈ support, p)
    (markPositive : 0 < mark) :
    log (modulus : ℝ) ≤ 120 := by
  have prime (p : ℕ) (member : p ∈ support) := ordinaryPilotPruningBases_prime p (within member)
  have productPositive : 0 < mark * ∏ p ∈ support, p :=
    Nat.mul_pos markPositive (prod_pos (fun p member => (prime p member).pos))
  have realBound : (modulus : ℝ) ≤ (mark : ℝ) * ∏ p ∈ support, (p : ℝ) := by
    have casted : (modulus : ℝ) ≤ ((mark * ∏ p ∈ support, p : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd productPositive divides
    simpa only [Nat.cast_mul, Nat.cast_prod] using casted
  have combined : (modulus : ℝ) ≤ exp ((65 / 192) * log (N : ℝ) + 99) := by
    rw [exp_add]
    exact realBound.trans (mul_le_mul markUpper (ordinaryPilotPruningSupport_product_le within)
      (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (exp_pos _).le)
  rw [← log_exp ((120 : ℝ))]
  apply log_le_log (Nat.cast_pos.mpr positive)
  exact combined.trans (exp_le_exp.mpr (by linarith only [right]))

def ordinaryPilotPrunedQuadraticColumn (N modulus : ℕ) (χ : DirichletCharacter ℂ modulus) : ℂ :=
  ∑ n ∈ (range N).filter (fun n => n.Coprime N ∧ ∀ p ∈ ordinaryPilotPruningBases, ¬p ∣ n),
    (ordinaryMangoldtWeight N n : ℂ) * χ (n : ZMod modulus)

theorem ordinaryPilotPrunedQuadraticColumn_eq (N modulus : ℕ) (χ : DirichletCharacter ℂ modulus) :
    ordinaryPilotPrunedQuadraticColumn N modulus χ =
      prunedQuadraticColumn N modulus ordinaryPilotPruningBases χ := by
  simp [ordinaryPilotPrunedQuadraticColumn, prunedQuadraticColumn, prunedColumn,
    ordinaryMangoldtWeight, ChenSections.LowerOrdinaryProof.mangoldtWeight]

set_option maxHeartbeats 2000000 in
/-- The actual 22-prime-pruned column has the analytic coefficient
from the unified manuscript. -/
theorem ordinaryPilotPrunedQuadratic_GRH [GeneralizedRiemannHypothesis] {N modulus : ℕ}
    [NeZero modulus] (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (level : log (modulus : ℝ) ≤ 120) (χ : DirichletCharacter ℂ modulus) :
    ‖ordinaryPilotPrunedQuadraticColumn N modulus χ - (if χ = 1 then (N : ℂ) / 6 else 0)‖ ≤
      sqrt (N : ℝ) * ((50 / 193) * log (χ.conductor : ℝ) + (if χ = 1 then (3 / 5 : ℝ) else 0)) := by
  have bound := ordinaryShapePrunedQuadratic_individual (N := N) χ ordinaryPilotPruningBases
    ordinaryPilotPruningBases_prime (by rw [ordinaryPilotPruningBases_card]; decide)
    (by linarith only [left]) (by linarith only [right]) level
  by_cases principal : χ = 1
  · simpa only [ordinaryPilotPrunedQuadraticColumn_eq, ite_eq_left principal] using bound
  · simpa only [ordinaryPilotPrunedQuadraticColumn_eq, ite_eq_right principal] using bound

#print axioms ordinaryPilotPrunedDivisorModulus_log_le
#print axioms ordinaryPilotPrunedQuadraticColumn_eq
#print axioms ordinaryPilotPrunedQuadratic_GRH

end
end UnifiedSievePilot
