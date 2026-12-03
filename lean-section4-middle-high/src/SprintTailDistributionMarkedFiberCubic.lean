import SprintTailDistributionPhysicalFibers

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical

/-- For an actual marked predecessor word of rank two or higher, the
earliest marked Rosser test gives the cubic condition on its first prime. -/
theorem tailDistributionMarkedFiber_firstCubic [GeneralizedRiemannHypothesis]
    {N last mark : ℕ} (tail : 280 ≤ log (N : ℝ)) (lastLower : 11 ≤ last)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1)
    {earlier : List ℕ} (nonempty : earlier ≠ [])
    (member : (mark, earlier) ∈ tailDistributionMarkedFiber N last sample) :
    (mark : ℝ) * (earlier.headD 0 : ℝ)^3 < exp (((19 / 40) / 0.9986) * log (N : ℝ)) := by
  obtain ⟨markMember, previousMember⟩ := tailDistributionMarkedFiber_mem.mp member
  have markPrime := (tail_distribution_lowMark_support markMember).1
  have support := tailDistributionPreviousFiber_support tail markPrime.pos sample unit previousMember
  obtain ⟨block, inFiber, replace⟩ := mem_image.mp previousMember
  obtain ⟨physicalBlock, endAtLast⟩ := mem_filter.mp inFiber
  have split : block.1 = earlier ++ [last] := by rwa [replace] at endAtLast
  cases earlier with
  | nil => exact (nonempty rfl).elim
  | cons first rest =>
    have firstPredecessor := support.2.1 (show first ∈ (first :: rest).toFinset by simp)
    have firstLarger := (mem_filter.mp firstPredecessor).2
    have firstPrime := (mem_filter.mp (mem_filter.mp firstPredecessor).1).2.2
    have notTwelve : first ≠ 12 := by rintro rfl; norm_num at firstPrime
    have firstLower : 13 ≤ first := by omega
    have present := List.mem_toFinset.mp physicalBlock
    unfold tailDistributionPhysicalBlockList at present
    rw [if_neg markPrime.ne_one] at present
    have decomposition : block.1 = first :: (rest ++ [last]) := by simpa using split
    exact tailRosserPhysicalBlock_markedFirstCubic tail markPrime.pos firstLower sample unit decomposition present

#print axioms tailDistributionMarkedFiber_firstCubic

end UnifiedSievePilot
