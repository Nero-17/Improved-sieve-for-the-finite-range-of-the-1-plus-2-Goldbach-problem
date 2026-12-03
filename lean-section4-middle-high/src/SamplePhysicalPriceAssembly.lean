import SwitchedCoreDiagonal
import PilotBudgetAssembly
import OrdinaryTerminalGRH

namespace UnifiedSievePilot

open Finset Real ChenSections ChenMiddle.Conversion ChenSections.SectionFourPrincipal
open scoped Classical

noncomputable section

def switchedPilotMellinWeight (N : ℕ) (t : ℕ × ℕ × ℕ) : ℝ :=
  log (N : ℝ) * quadraticProfile (log (N : ℝ)) 4 (((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) / N)

def switchedPilotDiagonal (N : ℕ) : ℂ :=
  let radius := ⌊switchedRadius (log (N : ℝ))⌋₊
  let indices := switchedDivisorIndices (switchedEligiblePrimes radius) radius
  ∑ factors ∈ indices, switchedCorePacketTerm N radius (switchedPilotMellinWeight N) factors factors ∅ ∅

def switchedPilotSpectrum (N : ℕ) : ℂ :=
  let radius := ⌊switchedRadius (log (N : ℝ))⌋₊
  let indices := switchedDivisorIndices (switchedEligiblePrimes radius) radius
  ∑ first ∈ indices, ∑ second ∈ indices, ∑ head ∈ (switchedActiveHead N).powerset,
    ∑ selected ∈ (first ∩ second).powerset,
      if second = first ∧ head = ∅ ∧ selected = ∅ then 0
      else switchedCorePacketTerm N radius (switchedPilotMellinWeight N) first second head selected

def switchedPilotTailScale (N : ℕ) : ℝ := (N : ℝ) / 6 * switchedAllActiveTailVolume N

theorem switchedPilotHeadVolume_pos (N : ℕ) : 0 < ordinaryHeadVolume N := by
  unfold ordinaryHeadVolume
  apply Finset.prod_pos
  intro p member
  have primeLower : (2 : ℝ) < p := by exact_mod_cast ((mem_ordinaryHeadPrimes_iff p).mp member).1
  unfold ordinaryLocalDensity
  split
  · unfold rootPrimeDensity
    exact sub_pos.mpr ((div_lt_one (show (0 : ℝ) < (p : ℝ) - 1 by linarith)).mpr (by linarith))
  · norm_num

theorem switchedCoreScore_le_dirichlet_prices {N : ℕ} {principalPrice spectralPrice : ℝ}
    (left : 46.43 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 46.67)
    (principal : (switchedPilotDiagonal N).re ≤ principalPrice * switchedPilotTailScale N)
    (spectral : (switchedPilotSpectrum N).re ≤ spectralPrice * switchedPilotTailScale N) :
    switchedCoreScore N ⌊switchedRadius (log (N : ℝ))⌋₊ ≤
      (principalPrice + spectralPrice) * (((N : ℝ) / 6) * ordinaryHeadVolume N * switchedAllActiveTailVolume N) := by
  have positive : 0 < log (N : ℝ) := by linarith only [left]
  have weightBound := switchedCoreScore_le_MellinWeighted (radius := ⌊switchedRadius (log (N : ℝ))⌋₊) positive
  have expansion :
      Complex.ofReal (switchedCoreWithWeight N ⌊switchedRadius (log (N : ℝ))⌋₊ (switchedPilotMellinWeight N)) =
        Complex.ofReal (ordinaryHeadVolume N) * (switchedPilotDiagonal N + switchedPilotSpectrum N) :=
    switchedCoreWithWeight_eq_diagonal_and_spectrum left right (switchedPilotMellinWeight N)
  have realExpansion := congrArg Complex.re expansion
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re] at realExpansion
  calc
    _ ≤ switchedCoreWithWeight N ⌊switchedRadius (log (N : ℝ))⌋₊ (switchedPilotMellinWeight N) := weightBound
    _ = ordinaryHeadVolume N * ((switchedPilotDiagonal N).re + (switchedPilotSpectrum N).re) := realExpansion
    _ ≤ ordinaryHeadVolume N * (principalPrice * switchedPilotTailScale N +
        spectralPrice * switchedPilotTailScale N) :=
      mul_le_mul_of_nonneg_left (add_le_add principal spectral) (switchedPilotHeadVolume_pos N).le
    _ = _ := by unfold switchedPilotTailScale; ring

/-- Complete price assembly for the sample, on the true pruned ordinary
sum and the two parts of the physical switched score. -/
theorem sample_pilot_physical_prices [GeneralizedRiemannHypothesis] {N : ℕ}
    (left : 46.43 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 46.67)
    (bases : Finset ℕ) (prime : ∀ p ∈ bases, p.Prime) (small : (bases.card : ℝ) ≤ sqrt (N : ℝ))
    (ordinary : 0.236390321022 * sieveScale N + sampleOmittedRefund N ≤ ordinaryPrunedMangoldtScore N bases)
    (principal : (switchedPilotDiagonal N).re ≤ (0.210727 + 0.001242 + 0.000599) * switchedPilotTailScale N)
    (spectral : (switchedPilotSpectrum N).re ≤ 0.019461111872 * switchedPilotTailScale N) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have lower : (4643 / 100 : ℝ) ≤ log (N : ℝ) := by linarith only [left]
  have upper : log (N : ℝ) ≤ (4667 / 100 : ℝ) := by linarith only [right]
  have terminal : ordinaryTerminalCost N bases ≤ 0.0039003 * sieveScale N :=
    ordinaryPilot_terminalCharges_le_GRH lower upper bases small
  have switched := switchedCoreScore_le_dirichlet_prices left right principal spectral
  exact sample_representation_of_price_components left right prime ordinary terminal
    (by norm_num) (by norm_num) switched (by norm_num)

#print axioms switchedCoreScore_le_dirichlet_prices
#print axioms sample_pilot_physical_prices

end

end UnifiedSievePilot
