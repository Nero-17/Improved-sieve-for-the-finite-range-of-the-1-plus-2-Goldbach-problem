import SprintRosserFiniteIntegral
import SprintRosserScale
import SprintRosserClassical

namespace UnifiedSievePilot

open MeasureTheory Set
open ChenSections.UpperMassProof
open scoped ENNReal

noncomputable section

private theorem untested_rank_zero_of_not_odd (rank : ℕ) (capacity top : ℝ)
    (notOdd : ¬rank % 2 = 1) : continuousFirstRejectionAtRank false rank capacity 1 top = 0 := by
  have empty : continuousFirstRejectionDomain false rank capacity 1 top = ∅ := by
    ext labels
    simp [continuousFirstRejectionDomain, rosserLevelTested, notOdd]
  simp [continuousFirstRejectionAtRank, empty]

/-- At a relative capacity above two the even continuation after increasing
the level is no larger than the old first-rejection payment. -/
theorem rosserTruncatedMass_evenContinuation (depth : ℕ) (capacity top : ℝ)
    (topLower : 1 ≤ top) (capacityAbove : 2 * top < capacity) :
    rosserTruncatedMass depth false capacity top ≤ ENNReal.ofReal (1 / top) := by
  classical
  have topPositive : 0 < top := zero_lt_one.trans_le topLower
  have levelAbove : (2 : ℝ) ≤ capacity / top :=
    (le_div_iff₀ topPositive).mpr capacityAbove.le
  let oddRanks := (Finset.range depth).filter (fun rank => rank % 2 = 1)
  let geometricAt (k : ℕ) := geometricTerm (2 * k + 1) (capacity / top)
  have oddIndex (rank : ℕ) (member : rank ∈ oddRanks) : rank = 2 * (rank / 2) + 1 := by
    have odd := (Finset.mem_filter.mp member).2
    omega
  have injectiveAt {first second : ℕ} (firstOdd : first ∈ oddRanks) (secondOdd : second ∈ oddRanks)
      (same : first / 2 = second / 2) : first = second := by
    have firstIndex := oddIndex first firstOdd
    have secondIndex := oddIndex second secondOdd
    omega
  have within : oddRanks.image (fun rank => rank / 2) ⊆ Finset.range depth := by
    intro k member
    obtain ⟨rank, rankMember, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_range.mpr ((Nat.div_le_self rank 2).trans_lt
      (Finset.mem_range.mp (Finset.mem_filter.mp rankMember).1))
  have geometricBound : (∑ rank ∈ oddRanks, geometricTerm rank (capacity / top)) ≤ 1 := by
    calc
      _ = ∑ rank ∈ oddRanks, geometricAt (rank / 2) := by
        apply Finset.sum_congr rfl
        intro rank member
        exact congrArg (fun n => geometricTerm n (capacity / top)) (oddIndex rank member)
      _ = ∑ k ∈ oddRanks.image (fun rank => rank / 2), geometricAt k :=
        (Finset.sum_image (fun _ firstMember _ secondMember => injectiveAt firstMember secondMember)).symm
      _ ≤ ∑ k ∈ Finset.range depth, geometricAt k := Finset.sum_le_sum_of_subset within
      _ ≤ 1 := SprintRosserClassical.even_geometric_finite_le_one levelAbove depth
  rw [← continuousFirstRejection_depthSum_eq_truncatedMass]
  calc
    _ = ∑ rank ∈ oddRanks, continuousFirstRejectionAtRank false rank capacity 1 top := by
      rw [show oddRanks = (Finset.range depth).filter (fun rank => rank % 2 = 1) from rfl,
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro rank _
      by_cases odd : rank % 2 = 1
      · simp [odd]
      · simp [odd, untested_rank_zero_of_not_odd rank capacity top odd]
    _ ≤ ∑ rank ∈ oddRanks, ENNReal.ofReal top⁻¹ * geometricTerm rank (capacity / top) :=
      Finset.sum_le_sum (fun rank _ =>
        continuousFirstRejectionAtRank_le_geometric false rank capacity topPositive)
    _ = ENNReal.ofReal top⁻¹ * ∑ rank ∈ oddRanks, geometricTerm rank (capacity / top) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := by
      simpa only [one_div, mul_one] using
        mul_le_mul_of_nonneg_left geometricBound (zero_le : 0 ≤ ENNReal.ofReal top⁻¹)

theorem rosserTruncatedMass_antitone (depth : ℕ) (startsTested : Bool) (top : ℝ) :
    Antitone (fun capacity => rosserTruncatedMass depth startsTested capacity top) :=
  rosserTruncatedMass_antitone_capacity rosserTruncatedMass_evenContinuation depth startsTested top

#print axioms rosserTruncatedMass_evenContinuation
#print axioms rosserTruncatedMass_antitone

end

end UnifiedSievePilot
