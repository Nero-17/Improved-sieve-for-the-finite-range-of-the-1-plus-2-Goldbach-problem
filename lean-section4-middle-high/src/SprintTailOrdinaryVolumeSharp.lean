import SprintTailSwitchedVolume
import SprintTailSwitchedVirtual

namespace UnifiedSievePilot

open Finset Real ChenSections UpperProduct
open scoped Classical

noncomputable section

private def twinHeadPrimes : Finset ℕ := (range 600).filter fun p => p.Prime ∧ 2 < p

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
private theorem twinFinite600_bounds : (0.66031 : ℝ) ≤ finiteTwinProduct 600 ∧ finiteTwinProduct 600 ≤ 0.66032 := by
  have domains : oddPrimesBelow 600 = twinHeadPrimes := by
    unfold oddPrimesBelow primesBelow twinHeadPrimes
    rw [show ⌈(600 : ℝ)⌉₊ = (600 : ℕ) by norm_num]
    rw [filter_filter]
  unfold finiteTwinProduct
  rw [domains]
  let product := ∏ p ∈ twinHeadPrimes, (1 - 1 / ((p : ℚ) - 1)^2)
  have directed : (66031 / 100000 : ℚ) ≤ product ∧ product ≤ (66032 / 100000 : ℚ) := by
    decide +kernel
  have lower := (Rat.cast_le (K := ℝ)).mpr directed.1
  have upper := (Rat.cast_le (K := ℝ)).mpr directed.2
  dsimp only [product] at lower upper
  push_cast at lower upper
  unfold twinFactor
  norm_num at lower upper ⊢
  exact ⟨lower, upper⟩

theorem sprintTail_infiniteTwin_lower : (0.6592 : ℝ) ≤ infiniteTwinProduct := by
  have positive : 0 < infiniteTwinProduct := Manuscript.oddPrime_product_pos
  have ratio := (div_le_iff₀ positive).mp (twinProduct_ratio 600 (by norm_num)).2
  have lower : (0.66031 : ℝ) ≤ (1 + 1 / ((600 : ℝ) - 2)) * infiniteTwinProduct := twinFinite600_bounds.1.trans ratio
  linarith only [lower]

theorem sprintTail_infiniteTwin_upper : infiniteTwinProduct ≤ (0.66032 : ℝ) := by
  have positive : 0 < infiniteTwinProduct := Manuscript.oddPrime_product_pos
  exact ((one_le_div positive).mp (twinProduct_ratio 600 (by norm_num)).1).trans twinFinite600_bounds.2

/-- The unpruned odd-prime volume used in the ordinary marked square is
the same product as the all-odd switched volume. -/
theorem sprintTailOrdinaryPrimeVolume_eq_allOdd {N : ℕ} (positive : 0 < N) :
    ordinaryPrimeVolumeBefore (exp ((3 / 32) * log (N : ℝ))) = sprintTailSwitchedAllOddVolume N := by
  let cutoff := exp ((3 / 32) * log (N : ℝ))
  have cutoffPos : 0 ≤ cutoff := (exp_pos _).le
  unfold ordinaryPrimeVolumeBefore sprintTailSwitchedAllOddVolume
  apply prod_congr
  · ext p
    simp only [mem_filter, mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨_, above, prime, below⟩
      exact ⟨Nat.le_floor below.le, above, prime⟩
    · rintro ⟨below, above, prime⟩
      have bound : (p : ℝ) ≤ cutoff := (Nat.le_floor_iff cutoffPos).mp below
      have before := lt_of_le_of_ne bound (Ne.symm (ordinaryPrimeCutoff_ne_prime positive prime))
      have inRange : p ≤ ⌈cutoff⌉₊ := by exact_mod_cast bound.trans (Nat.le_ceil cutoff)
      exact ⟨inRange, above, prime, before⟩
  · intro p _
    rfl

theorem sprintTailOrdinaryPrimeVolume_sharp [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 280 ≤ log (N : ℝ)) :
    (0.740 : ℝ) / ((3 / 32) * log (N : ℝ)) ≤
      ordinaryPrimeVolumeBefore (exp ((3 / 32) * log (N : ℝ))) := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at tail)
  have lengthPos : 0 < log (N : ℝ) := by linarith only [tail]
  have cutoffSeven : (7 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)) := by
    linarith only [tail, add_one_le_exp ((3 / 32) * log (N : ℝ))]
  have volume := sprintTailSwitched_allActiveVolume_lower tail
  rw [← sprintTailSwitched_allOddVolume_eq (N := N) cutoffSeven,
    ← sprintTailOrdinaryPrimeVolume_eq_allOdd positive] at volume
  refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans volume
  have gamma : 1 / (1.78108 : ℝ) ≤ exp (-eulerMascheroniConstant) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) EulerGamma.exp_gamma_bounds.2.le
  calc
    _ ≤ 2 * (1 / 1.78108) * 0.6592 * (1 - 0.000222) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left gamma (by norm_num)) sprintTail_infiniteTwin_lower
        (by norm_num) (by positivity)) (by norm_num)

#print axioms sprintTail_infiniteTwin_lower
#print axioms sprintTailOrdinaryPrimeVolume_sharp

end

end UnifiedSievePilot
