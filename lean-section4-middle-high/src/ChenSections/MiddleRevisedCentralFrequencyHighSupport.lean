import ChenSections.MiddleRevisedCentralFrequencyConductorProfile
import ChenSections.MiddleRevisedCentralFrequencyConductorTotals
import ChenSections.MiddleRevisedCentralFrequencyTailReciprocal

namespace ChenSections.MiddleRevised

open Finset Real
open scoped Classical

noncomputable section

def commonFrequencyHighColumns (N : ℕ) (length : ℝ) : Finset ℕ :=
  (commonFrequencyCoprimePrefix (upperSwitchSelbergLevel length)).filter (fun j => j.Coprime N)

def commonFrequencyGroupCut (length : ℝ) (head j v : ℕ) : ℝ :=
  commonFrequencyCut length / sqrt ((head * j * v : ℕ) : ℝ)

/-- The possible high-conductor groups retain the exact `u_* < U` restriction. -/
def commonFrequencyHighVSet (N : ℕ) (length : ℝ) (head r j : ℕ) : Finset ℕ :=
  let R := upperSwitchSelbergLevel length
  let width := commonFrequencyGroupWidth R r j
  (upperSwitchSelbergIndices N R).filter (fun v : ℕ => (v : ℝ) ≤ width ∧ commonFrequencyGroupCut length head j v < width)

/-- The primitive moduli over a fixed high-conductor group. -/
def commonFrequencyHighUSet (N : ℕ) (length : ℝ) (head r j v : ℕ) : Finset ℕ :=
  let R := upperSwitchSelbergLevel length
  (upperSwitchSelbergIndices N R).filter (fun u : ℕ =>
    commonFrequencyGroupCut length head j v < (u : ℝ) ∧ (u : ℝ) ≤ commonFrequencyGroupWidth R r j ∧
      (2 * (head * j * v)).Coprime u)

theorem commonFrequency_groupWidth_bounds {N r j : ℕ} {length : ℝ}
    (rMem : r ∈ upperSwitchSelbergIndices N (upperSwitchSelbergLevel length))
    (jMem : j ∈ commonFrequencyHighColumns N length) :
    0 < commonFrequencyGroupWidth (upperSwitchSelbergLevel length) r j ∧
      commonFrequencyGroupWidth (upperSwitchSelbergLevel length) r j ≤ upperSwitchSelbergLevel length := by
  have rPos : 0 < r := (mem_upperSwitchSelbergIndices.mp rMem).1
  have jPos := (mem_commonFrequencyCoprimePrefix.mp (mem_filter.mp jMem).1).1
  have denomPos : (0 : ℝ) < (r : ℝ) * j := mul_pos (Nat.cast_pos.mpr rPos) (Nat.cast_pos.mpr jPos)
  have denomOne : (1 : ℝ) ≤ (r : ℝ) * j := by exact_mod_cast Nat.mul_pos rPos jPos
  exact ⟨div_pos (exp_pos _) denomPos, div_le_self (exp_pos _).le denomOne⟩

theorem commonFrequency_highV_bounds {N head r j v : ℕ} {length : ℝ} (headDvd : head ∣ 105)
    (rMem : r ∈ upperSwitchSelbergIndices N (upperSwitchSelbergLevel length))
    (jMem : j ∈ commonFrequencyHighColumns N length) (vMem : v ∈ commonFrequencyHighVSet N length head r j) :
    0 < head * j * v ∧ ((head * j * v : ℕ) : ℝ) ≤ 105 * upperSwitchSelbergLevel length ∧
      commonFrequencyMinimumConductor length ≤ commonFrequencyGroupCut length head j v ∧
      commonFrequencyGroupCut length head j v < commonFrequencyGroupWidth (upperSwitchSelbergLevel length) r j := by
  have headPos := Nat.pos_of_dvd_of_pos headDvd (by decide : 0 < (105 : ℕ))
  have rPos : 0 < r := (mem_upperSwitchSelbergIndices.mp rMem).1
  have jPos := (mem_commonFrequencyCoprimePrefix.mp (mem_filter.mp jMem).1).1
  obtain ⟨vIndexed, width, cut⟩ := Finset.mem_filter.mp vMem
  have vPos : 0 < v := (mem_upperSwitchSelbergIndices.mp vIndexed).1
  have modulusPos := Nat.mul_pos (Nat.mul_pos headPos jPos) vPos
  have vLevel : ((r * j * v : ℕ) : ℝ) ≤ upperSwitchSelbergLevel length := by
    have denominatorPos : (0 : ℝ) < (r : ℝ) * j := mul_pos (Nat.cast_pos.mpr rPos) (Nat.cast_pos.mpr jPos)
    have bound := (le_div_iff₀ denominatorPos).mp width
    simpa only [Nat.cast_mul, mul_comm (v : ℝ)] using bound
  have modulusBound := commonFrequency_head_middle_le headDvd rPos vLevel
  exact ⟨modulusPos, modulusBound, commonFrequency_minimum_le_conductor_cut length (Nat.cast_pos.mpr modulusPos) modulusBound, cut⟩

theorem commonFrequency_high_weighted_prefix_le_actual {N : ℕ} {R upper : ℝ} (positive : 0 < N)
    (RPos : 0 < R) (upperNonneg : 0 ≤ upper) (points : Finset ℕ)
    (supported : ∀ n ∈ points, n ∈ upperSwitchSelbergIndices N R ∧ (n : ℝ) ≤ upper) :
    commonFrequencyTailWeight (upperSwitchSelbergLargeCorrection N 7) (log (N : ℝ)) *
      (∑ n ∈ points, commonFrequencySelbergC n) ≤ 0.237 * upper + 1100 * commonFrequencyHarmonicUpper R := by
  have weightNonneg := (commonFrequency_tail_weight_pos (length := log (N : ℝ))
    (upperSwitchSelbergLargeCorrection_pos N 7)).le
  have inclusion : points ⊆ (upperSwitchSelbergIndices N R).filter (fun n : ℕ => 0 < (n : ℝ) ∧ (n : ℝ) ≤ upper) := by
    intro n member
    obtain ⟨indexed, below⟩ := supported n member
    exact mem_filter.mpr ⟨indexed, Nat.cast_pos.mpr (mem_upperSwitchSelbergIndices.mp indexed).1, below⟩
  have prefixBound := commonFrequency_weighted_tail_interval_le (N := N) (R := R) positive (lower := 0) le_rfl upperNonneg RPos
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg inclusion
    (fun n _ _ => commonFrequency_selbergC_nonneg n)) weightNonneg).trans
  simpa only [sub_zero] using prefixBound

#print axioms commonFrequency_highV_bounds
#print axioms commonFrequency_high_weighted_prefix_le_actual

end

end ChenSections.MiddleRevised
