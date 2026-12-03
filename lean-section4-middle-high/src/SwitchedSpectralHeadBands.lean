import SwitchedHeadCharacters
import SwitchedFiniteConvolution

namespace UnifiedSievePilot

open Finset

private def headSpacingRat (head : Finset ℕ) : ℚ :=
  ∏ p ∈ head, (2 * (p : ℚ) - 3) / ((p : ℚ) * ((p : ℚ) - 2))

private theorem headSpacingRat_cast (head : Finset ℕ) :
    (headSpacingRat head : ℝ) =
      ∏ p ∈ head, (2 * (p : ℝ) - 3) / ((p : ℝ) * ((p : ℝ) - 2)) := by
  unfold headSpacingRat
  push_cast <;> rfl

private theorem activeHead_subset_headPrimes (N : ℕ) : switchedActiveHead N ⊆ ordinaryHeadPrimes := by
  intro p member
  exact (mem_filter.mp member).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem headTable_checked : ∀ head ∈ ordinaryHeadPrimes.powerset,
    ∃ row ∈ switchedFiniteHeads,
      row.modulus = (∏ p ∈ head, p) ∧
        row.band = switchedDyadicBand row.modulus ∧
        headSpacingRat head ≤ (row.spacing : ℚ) / 10 ^ 12 := by
  decide +kernel

/-- Every active head conductor occurs in the eight-entry finite spectrum.
The spacing entry rounds the actual local product upward. -/
theorem switchedHeadBand_exists {N : ℕ} {head : Finset ℕ} (included : head ⊆ switchedActiveHead N) :
    ∃ row ∈ switchedFiniteHeads,
      row.modulus = (∏ p ∈ head, p) ∧
        row.band = switchedDyadicBand row.modulus ∧
        (∏ p ∈ head, (2 * (p : ℝ) - 3) / ((p : ℝ) * ((p : ℝ) - 2))) ≤
          (row.spacing : ℝ) / 10 ^ 12 := by
  obtain ⟨row, recorded, modulus, band, spacing⟩ := headTable_checked head
    (mem_powerset.mpr (included.trans (activeHead_subset_headPrimes N)))
  refine ⟨row, recorded, modulus, band, ?_⟩
  have comparison := (Rat.cast_le (K := ℝ)).mpr spacing
  push_cast at comparison
  rwa [headSpacingRat_cast] at comparison

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem headModuli_checked : ∀ first ∈ ordinaryHeadPrimes.powerset,
    ∀ second ∈ ordinaryHeadPrimes.powerset,
      (∏ p ∈ first, p) = (∏ p ∈ second, p) → first = second := by
  decide +kernel

/-- Distinct active head subsets have distinct conductor moduli. -/
theorem switchedHeadModulus_injOn (N : ℕ) :
    Set.InjOn (fun head : Finset ℕ => ∏ p ∈ head, p)
      (↑(switchedActiveHead N).powerset : Set (Finset ℕ)) := by
  intro first firstMem second secondMem same
  exact headModuli_checked first (mem_powerset.mpr ((mem_powerset.mp firstMem).trans (activeHead_subset_headPrimes N)))
    second (mem_powerset.mpr ((mem_powerset.mp secondMem).trans (activeHead_subset_headPrimes N))) same

theorem switchedHeadModulus_pos {N : ℕ} {head : Finset ℕ} (included : head ⊆ switchedActiveHead N) :
    0 < ∏ p ∈ head, p := by
  apply Finset.prod_pos
  intro p member
  exact ((mem_ordinaryHeadPrimes_iff p).mp (activeHead_subset_headPrimes N (included member))).2.2.pos

theorem switchedHeadSpacing_pos {N : ℕ} {head : Finset ℕ} (included : head ⊆ switchedActiveHead N) :
    0 < ∏ p ∈ head, (2 * (p : ℝ) - 3) / ((p : ℝ) * ((p : ℝ) - 2)) := by
  apply Finset.prod_pos
  intro p member
  have large : (2 : ℝ) < p := by
    exact_mod_cast ((mem_ordinaryHeadPrimes_iff p).mp (activeHead_subset_headPrimes N (included member))).1
  exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))

theorem switchedFiniteHead_pos {row : SwitchedFiniteHead} (recorded : row ∈ switchedFiniteHeads) :
    0 < row.modulus ∧ 0 < row.spacing := by
  have allPositive : ∀ entry ∈ switchedFiniteHeads, 0 < entry.modulus ∧ 0 < entry.spacing := by
    decide +kernel
  exact allPositive row recorded

#print axioms switchedHeadBand_exists
#print axioms switchedHeadModulus_injOn
#print axioms switchedHeadModulus_pos
#print axioms switchedHeadSpacing_pos
#print axioms switchedFiniteHead_pos

end UnifiedSievePilot
