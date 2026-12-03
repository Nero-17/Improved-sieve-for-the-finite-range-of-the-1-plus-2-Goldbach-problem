import OrdinaryTerminalFourier
import ChenSections.SectionFourProgressionQuadraticIndividual

namespace UnifiedSievePilot

open Finset Real ChenSections ChenSections.SectionFourProgression
open scoped Classical

noncomputable section

set_option linter.concreteInstances false

private theorem terminalQuadraticCharacterColumn_eq (N modulus : ℕ) (χ : DirichletCharacter ℂ modulus) :
    terminalQuadraticCharacterColumn N modulus χ = prunedQuadraticColumn N modulus ∅ χ := by
  simp [terminalQuadraticCharacterColumn, prunedQuadraticColumn, prunedColumn,
    ordinaryMangoldtWeight, ChenSections.LowerOrdinaryProof.mangoldtWeight]

set_option maxHeartbeats 2000000 in
/-- The actual reduced-residue estimates required by the four-head square
certificate follow from the original ordinary progression theorem. -/
theorem ordinaryPilotResidueError_of_GRH [GeneralizedRiemannHypothesis] {N : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100) :
    ordinaryPilotResidueError N := by
  apply ordinaryPilotResidueError_of_quadraticColumns left right
  intro modulus instanceNeZero level χ
  let _ : NeZero modulus := instanceNeZero
  have bound := pruned_quadratic_individual (N := N) χ ∅
    (by simp) (by simp) (by linarith only [left]) level
  by_cases principal : χ = 1
  · simpa only [terminalQuadraticCharacterColumn_eq, ite_eq_left principal] using bound
  · simpa only [terminalQuadraticCharacterColumn_eq, ite_eq_right principal] using bound

theorem ordinaryPilot_score_from_pruned_GRH [GeneralizedRiemannHypothesis] {N : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (bases : Finset ℕ) (prime : ∀ p ∈ bases, p.Prime) (small : (bases.card : ℝ) ≤ sqrt (N : ℝ)) :
    ordinaryPrunedMangoldtScore N bases - 0.0039003 * sieveScale N ≤ actualOrdinaryScore N :=
  ordinaryPilot_score_from_pruned left right (ordinaryPilotResidueError_of_GRH left right) bases prime small

theorem ordinaryPilot_terminalCharges_le_GRH [GeneralizedRiemannHypothesis] {N : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (bases : Finset ℕ) (small : (bases.card : ℝ) ≤ sqrt (N : ℝ)) :
    (((N.sqrt : ℝ) + 1) * (log (N : ℝ) / 4) + 6 * ((bases.card : ℝ) * (log (N : ℝ) / 4))) +
      actualOrdinarySquareDeduction N ≤ 0.0039003 * sieveScale N :=
  ordinaryPilot_terminalCharges_le_from_residues left right (ordinaryPilotResidueError_of_GRH left right) bases small

/-- The terminal charge leaves the printed ordinary lower side as soon as
the actual preterminal pruned sum reaches the indicated coefficient. -/
theorem ordinaryPilot_row_lower_from_pruned_GRH [GeneralizedRiemannHypothesis] {N : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (bases : Finset ℕ) (prime : ∀ p ∈ bases, p.Prime) (small : (bases.card : ℝ) ≤ sqrt (N : ℝ))
    (preterminal : 0.236390321022 * sieveScale N ≤ ordinaryPrunedMangoldtScore N bases) :
    0.232490021022 * sieveScale N ≤ actualOrdinaryScore N := by
  have terminal := ordinaryPilot_score_from_pruned_GRH left right bases prime small
  linarith only [terminal, preterminal]

#print axioms ordinaryPilotResidueError_of_GRH
#print axioms ordinaryPilot_score_from_pruned_GRH
#print axioms ordinaryPilot_terminalCharges_le_GRH
#print axioms ordinaryPilot_row_lower_from_pruned_GRH

end
end UnifiedSievePilot
