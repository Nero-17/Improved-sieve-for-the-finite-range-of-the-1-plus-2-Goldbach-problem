import ChenSections.MiddleRevisedCentralFrequencyHighMassBounds
import ChenSections.MiddleRevisedCentralFrequencyHarmonicSieve

namespace ChenSections.MiddleRevised

open Finset Real

noncomputable section

/-- The outer reciprocal factor in the high conductor length term uses all three coprime harmonic sums. -/
theorem commonFrequency_high_outer_harmonic_le {N : ℕ} (positive : 0 < N) {R : ℝ}
    (RPos : 0 < R) (logLower : 17.375 ≤ log R) (vSet : ℕ → ℕ → Finset ℕ)
    (vIndexed : ∀ r ∈ upperSwitchSelbergIndices N R,
      ∀ j ∈ (commonFrequencyCoprimePrefix R).filter (fun j => j.Coprime N), vSet r j ⊆ upperSwitchSelbergIndices N R) :
    let W := commonFrequencyTailWeight (upperSwitchSelbergLargeCorrection N 7) (log (N : ℝ))
    W * (∑ r ∈ upperSwitchSelbergIndices N R, upperSwitchSelbergWeight r *
      ∑ j ∈ (commonFrequencyCoprimePrefix R).filter (fun j => j.Coprime N),
        ∑ v ∈ vSet r j, commonFrequencySelbergC v / ((j : ℝ) * v)) ≤
      exp (1 / 6) * commonFrequencyHarmonicUpper R ^ 3 := by
  intro W
  let rows := upperSwitchSelbergIndices N R
  let columns := (commonFrequencyCoprimePrefix R).filter (fun j => j.Coprime N)
  let harmonic := commonFrequencyCoprimeHarmonic N R
  have harmonicNonneg : 0 ≤ harmonic := commonFrequency_coprimeHarmonic_nonneg N R
  have WNonneg : 0 ≤ W := (commonFrequency_tail_weight_pos (upperSwitchSelbergLargeCorrection_pos N 7)).le
  have block (r : ℕ) (rMem : r ∈ rows) (j : ℕ) (jMem : j ∈ columns) :
      (∑ v ∈ vSet r j, commonFrequencySelbergC v / ((j : ℝ) * v)) ≤
        (1 / (j : ℝ)) * (exp (1 / 18) * harmonic) := by
    calc
      _ = (1 / (j : ℝ)) * (∑ v ∈ vSet r j, commonFrequencySelbergC v / (v : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        simp only [div_eq_mul_inv, one_mul, mul_inv_rev]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg (vIndexed r rMem j jMem) (fun v _ _ =>
          div_nonneg (commonFrequency_selbergC_nonneg v) (Nat.cast_nonneg _))).trans
          (commonFrequency_selbergC_reciprocal_sum_le N RPos.le)) (by positivity)
  have summed (r : ℕ) (member : r ∈ rows) :
      (∑ j ∈ columns, ∑ v ∈ vSet r j, commonFrequencySelbergC v / ((j : ℝ) * v)) ≤
        harmonic * (exp (1 / 18) * harmonic) := by
    rw [show harmonic = ∑ j ∈ columns, 1 / (j : ℝ) by rfl, Finset.sum_mul]
    exact Finset.sum_le_sum (fun j jMem => block r member j jMem)
  have unweighted : (∑ r ∈ rows, upperSwitchSelbergWeight r *
      ∑ j ∈ columns, ∑ v ∈ vSet r j, commonFrequencySelbergC v / ((j : ℝ) * v)) ≤ exp (1 / 6) * harmonic ^ 3 := by
    calc
      _ ≤ ∑ r ∈ rows, upperSwitchSelbergWeight r * (harmonic * (exp (1 / 18) * harmonic)) :=
        Finset.sum_le_sum fun r member => mul_le_mul_of_nonneg_left (summed r member) (upperSwitchSelbergWeight_nonneg r)
      _ = upperSwitchSelbergDenominator N R * (harmonic * (exp (1 / 18) * harmonic)) := by
        unfold upperSwitchSelbergDenominator
        rw [Finset.sum_mul]
      _ ≤ (exp (1 / 9) * harmonic) * (harmonic * (exp (1 / 18) * harmonic)) :=
        mul_le_mul_of_nonneg_right (commonFrequency_selbergWeight_sum_le N RPos.le) (by positivity)
      _ = _ := by
        rw [show (1 / 6 : ℝ) = 1 / 9 + 1 / 18 by norm_num, exp_add]
        ring
  calc
    _ ≤ W * (exp (1 / 6) * harmonic ^ 3) := mul_le_mul_of_nonneg_left unweighted WNonneg
    _ = exp (1 / 6) * (W * harmonic ^ 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (commonFrequency_actual_weighted_harmonic_cube positive RPos logLower) (exp_pos _).le

#print axioms commonFrequency_high_outer_harmonic_le

end

end ChenSections.MiddleRevised
