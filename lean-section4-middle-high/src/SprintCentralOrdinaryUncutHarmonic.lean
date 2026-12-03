import SprintTailOrdinaryWheelHarmonic
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Finset Real

open private tailThirtyHarmonicCoefficient coprimeHarmonicDefect coprimeHarmonicDefect_oscillation
  from SprintTailOrdinaryWheelHarmonic

private def centralUncutHarmonicAnchorSupport : Finset ℕ :=
  (Icc 1 12000).filter (fun n => n.Coprime 30)

private def centralUncutHarmonicAnchorTicks : ℕ :=
  ∑ n ∈ centralUncutHarmonicAnchorSupport, 10^12 / n

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem centralUncutHarmonicAnchor_counts :
    centralUncutHarmonicAnchorTicks = 3097250775524 ∧
      centralUncutHarmonicAnchorSupport.card = 3200 := by
  decide +kernel

private theorem centralUncutHarmonic_rounding (scale : ℕ) (scalePos : 0 < scale) (indices : Finset ℕ)
    (legal : ∀ n ∈ indices, 0 < n) :
    ((∑ n ∈ indices, scale / n : ℕ) : ℝ) / (scale : ℝ) ≤ (∑ n ∈ indices, (n : ℝ)⁻¹) ∧
      (∑ n ∈ indices, (n : ℝ)⁻¹) ≤ (((∑ n ∈ indices, scale / n : ℕ) : ℝ) + (indices.card : ℝ)) / (scale : ℝ) := by
  rw [Nat.cast_sum, add_div]
  simp only [sum_div]
  constructor
  · apply sum_le_sum
    intro n _
    apply (div_le_iff₀ (Nat.cast_pos.mpr scalePos)).mpr
    simpa only [div_eq_mul_inv, mul_comm] using
      (Nat.cast_div_le (m := scale) (n := n) (α := ℝ))
  · have cardTerm : (indices.card : ℝ) / (scale : ℝ) =
        ∑ _n ∈ indices, (1 : ℝ) / (scale : ℝ) := by simp [div_eq_mul_inv]
    rw [cardTerm, ← sum_add_distrib]
    apply sum_le_sum
    intro n member
    have positive := legal n member
    have realPositive : (0 : ℝ) < n := Nat.cast_pos.mpr positive
    have np : scale < (scale / n + 1) * n :=
      (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _)
    have xp : (scale : ℝ) ≤ (((scale / n : ℕ) : ℝ) + 1) * (n : ℝ) := by
      exact_mod_cast np.le
    change (n : ℝ)⁻¹ ≤ (((scale / n : ℕ) : ℝ) / (scale : ℝ) + 1 / (scale : ℝ))
    rw [← add_div, inv_eq_one_div]
    exact (div_le_div_iff₀ realPositive (Nat.cast_pos.mpr scalePos)).mpr (by simpa only [one_mul] using xp)

private theorem centralUncutHarmonicAnchor_interval :
    (3097250775524 : ℝ) / 10^12 ≤ tailThirtyHarmonic 12000 ∧
      tailThirtyHarmonic 12000 ≤ (3097250775524 + 3200 : ℝ) / 10^12 := by
  have equal : tailThirtyHarmonic 12000 = ∑ n ∈ centralUncutHarmonicAnchorSupport, (n : ℝ)⁻¹ := by
    unfold tailThirtyHarmonic centralUncutHarmonicAnchorSupport tailThirtyHarmonicCoefficient
    norm_num [← sum_filter]
  have rounded := centralUncutHarmonic_rounding (10^12) (by decide) centralUncutHarmonicAnchorSupport
    (fun n member => (mem_Icc.mp (mem_filter.mp member).1).1)
  push_cast only [Nat.cast_pow, Nat.cast_ofNat] at rounded
  change (centralUncutHarmonicAnchorTicks : ℝ) / 10^12 ≤ _ ∧
    _ ≤ ((centralUncutHarmonicAnchorTicks : ℝ) + (centralUncutHarmonicAnchorSupport.card : ℝ)) / 10^12 at rounded
  rw [← equal, centralUncutHarmonicAnchor_counts.1, centralUncutHarmonicAnchor_counts.2] at rounded
  exact rounded

private theorem centralUncutHarmonicAnchor_defect :
    |coprimeHarmonicDefect 12000 - (0.59254 : ℝ)| ≤ 0.00001 := by
  have checked :
      (0.59254 - 0.00001 : ℚ) ≤ 3097250775524 / 10^12 - (4 / 15) * (ordinaryRationalLog 12000 13 9).2 ∧
      (3097250775524 + 3200 : ℚ) / 10^12 - (4 / 15) * (ordinaryRationalLog 12000 13 9).1 ≤ 0.59254 + 0.00001 := by
    decide +kernel
  have lower := (Rat.cast_le (K := ℝ)).mpr checked.1
  have upper := (Rat.cast_le (K := ℝ)).mpr checked.2
  push_cast at lower upper
  norm_num at lower upper
  have logarithm := ordinaryRationalLog_sound (input := 12000) (scale := 13) (by decide) 9
  norm_num at logarithm
  have harmonic := centralUncutHarmonicAnchor_interval
  unfold coprimeHarmonicDefect
  rw [abs_le]
  exact ⟨by linarith only [lower, logarithm.2, harmonic.1], by linarith only [upper, logarithm.1, harmonic.2]⟩

/-- Uniform harmonic defect from the single directed finite mod-30 anchor. -/
theorem centralOrdinary_uncutHarmonic_bounds {x : ℝ} (positive : 0 < x) :
    |tailThirtyHarmonic x - ((4 / 15 : ℝ) * log x + 0.59254)| ≤ 2 / x + 0.00018 := by
  have difference : tailThirtyHarmonic x - ((4 / 15 : ℝ) * log x + 0.59254) =
      coprimeHarmonicDefect x - 0.59254 := by unfold coprimeHarmonicDefect; ring
  rw [difference]
  have triangle := abs_sub_le (coprimeHarmonicDefect x) (coprimeHarmonicDefect (12000 : ℝ)) 0.59254
  by_cases below : x ≤ 12000
  · have estimate := coprimeHarmonicDefect_oscillation positive below
    rw [abs_sub_comm] at estimate
    exact triangle.trans (by linarith only [estimate, centralUncutHarmonicAnchor_defect])
  · have estimate := coprimeHarmonicDefect_oscillation (by norm_num : (0 : ℝ) < 12000) (le_of_not_ge below)
    have lossNonnegative : 0 ≤ (2 : ℝ) / x := by positivity
    exact triangle.trans (by linarith only [estimate, centralUncutHarmonicAnchor_defect, lossNonnegative])

#print axioms centralOrdinary_uncutHarmonic_bounds

end UnifiedSievePilot
