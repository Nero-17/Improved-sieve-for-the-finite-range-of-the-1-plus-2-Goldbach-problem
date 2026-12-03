import SprintCentralVolumeTicks
import SprintCentralSwitchedVolume
import SprintTailOrdinaryVolumeSharp
import OrdinaryDirectedExp

namespace UnifiedSievePilot

open Finset Real ChenSections ChenSections.MiddleRevised UpperProduct

noncomputable section

private def centralOrdinaryTwinStep (ticks p : ℕ) : ℕ :=
  ticks * ((p - 1)^2 - 1) / (p - 1)^2

private theorem centralOrdinaryTwinStep_le (ticks : ℕ) {p : ℕ} (above : 2 < p) :
    (centralOrdinaryTwinStep ticks p : ℝ) ≤ (ticks : ℝ) * twinFactor p := by
  have denominator : (0 : ℝ) < (p : ℝ) - 1 := by
    have bound : (2 : ℝ) < p := by exact_mod_cast above
    linarith only [bound]
  have oneBelow : 1 ≤ p := by omega
  have squareBelow : 1 ≤ (p - 1)^2 := by
    rw [pow_two]
    exact Nat.mul_pos (by omega) (by omega)
  have raw := Nat.cast_div_le (m := ticks * ((p - 1)^2 - 1)) (n := (p - 1)^2) (α := ℝ)
  change (centralOrdinaryTwinStep ticks p : ℝ) ≤ _ at raw
  have changeBound : (((ticks * ((p - 1)^2 - 1) : ℕ) : ℝ) / (((p - 1)^2 : ℕ) : ℝ)) =
      (ticks : ℝ) * twinFactor p := by
    push_cast [Nat.cast_sub oneBelow, Nat.cast_sub squareBelow]
    unfold twinFactor
    field_simp [denominator.ne']
    <;> ring
  exact raw.trans_eq changeBound

private theorem centralOrdinaryTwinFold_le (primes : List ℕ) (ticks : ℕ)
    (large : ∀ p ∈ primes, 2 < p) :
    ((primes.foldl centralOrdinaryTwinStep ticks : ℕ) : ℝ) ≤ (ticks : ℝ) * (primes.map twinFactor).prod := by
  induction primes generalizing ticks with
  | nil => simp
  | cons prime rest recurse =>
    have first := large prime (by simp)
    have restLarge (p : ℕ) (member : p ∈ rest) := large p (List.mem_cons_of_mem _ member)
    have remaining : 0 ≤ (rest.map twinFactor).prod := by
      apply List.prod_nonneg
      intro value member
      obtain ⟨p, included, rfl⟩ := List.mem_map.mp member
      have bound : (2 : ℝ) < p := by exact_mod_cast restLarge p included
      have square : (1 : ℝ) ≤ ((p : ℝ) - 1)^2 := by nlinarith only [bound, sq_nonneg ((p : ℝ) - 2)]
      exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < ((p : ℝ) - 1)^2)).mpr square)
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    exact (recurse _ restLarge).trans ((mul_le_mul_of_nonneg_right
      (centralOrdinaryTwinStep_le ticks first) remaining).trans_eq (mul_assoc _ _ _))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem centralOrdinary_twin_lower : (0.660125 : ℝ) ≤ infiniteTwinProduct := by
  let primes := centralVolumePrimePrefix 16383
  have covered : 16383 * 16383 ≤ PsiFinite.baseCover := by decide +kernel
  have subset : primes.toFinset = oddPrimesBelow 16384 := by
    ext p
    simp only [primes, List.mem_toFinset, centralVolumePrimePrefix_mem covered, oddPrimesBelow, mem_filter,
      mem_primesBelow]
    have convert : (p : ℝ) < 16384 ↔ p ≤ 16383 := by exact_mod_cast Nat.lt_succ_iff
    rw [convert]
    tauto
  have natural : 660165590403627000 ≤ primes.foldl centralOrdinaryTwinStep (10^18) := by decide +kernel
  have rounded := centralOrdinaryTwinFold_le primes (10^18)
    (fun _ member => ((centralVolumePrimePrefix_mem covered).mp member).2.1)
  rw [← List.prod_toFinset _ (centralVolumePrimePrefix_nodup 16383), subset, ← finiteTwinProduct] at rounded
  have fixed := (show (660165590403627000 : ℝ) ≤ ((primes.foldl centralOrdinaryTwinStep (10^18) : ℕ) : ℝ) by
    exact_mod_cast natural).trans rounded
  have productPositive : 0 < infiniteTwinProduct := Manuscript.oddPrime_product_pos
  have known : finiteTwinProduct 16384 ≤ (1 + 1 / (16384 - 2 : ℝ)) * infiniteTwinProduct :=
    (div_le_iff₀ productPositive).mp (twinProduct_ratio 16384 (by norm_num)).2
  norm_num at fixed known
  linarith only [fixed, known]

theorem centralOrdinary_eulerConstant_lower :
    (0.74126 : ℝ) ≤ 2 * exp (-eulerMascheroniConstant) * infiniteTwinProduct := by
  have gamma : 1 / (1.78108 : ℝ) ≤ exp (-eulerMascheroniConstant) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) EulerGamma.exp_gamma_bounds.2.le
  calc
    _ ≤ 2 * (1 / 1.78108) * 0.660125 := by norm_num
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left gamma (by norm_num)) centralOrdinary_twin_lower
      (by norm_num) (by positivity)

private theorem centralOrdinary_markedVolume_preserveTwin [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) :
    let length := log (N : ℝ)
    (2 * exp (-eulerMascheroniConstant) * infiniteTwinProduct) * (1 - upperSwitchEulerError length) ≤
      ((3 / 32) * length) * ordinaryPrimeVolumeBefore (exp ((3 / 32) * length)) := by
  intro length
  have positive : 0 < (3 / 32 : ℝ) * length := by dsimp only [length]; linarith only [lower]
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lower)
  have cutoffSeven : (7 : ℝ) ≤ exp ((3 / 32) * length) := by
    have bound := add_one_le_exp ((3 / 32 : ℝ) * length)
    dsimp only [length] at bound ⊢
    linarith only [bound, lower]
  have volume := centralSwitched_allActiveVolume_lower lower
  dsimp only at volume
  rw [← sprintTailSwitched_allOddVolume_eq cutoffSeven, ← sprintTailOrdinaryPrimeVolume_eq_allOdd numberPositive] at volume
  have scaled := (div_le_iff₀ positive).mp volume
  rw [mul_comm (ordinaryPrimeVolumeBefore (exp ((3 / 32) * length))) ((3 / 32) * length)] at scaled
  exact scaled

/-- The ordinary physical prime volume satisfies the Euler correction
used by the middle-range distribution estimate. -/
theorem centralOrdinary_markedVolumeEuler [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) :
    let length := log (N : ℝ)
    (0.741 : ℝ) * (1 - 2 * exp (-((3 / 32) * length) / 2) / ((3 / 32) * length)) ≤
      ((3 / 32) * length) * ordinaryPrimeVolumeBefore (exp ((3 / 32) * length)) := by
  intro length
  have positive : 0 < (3 / 32 : ℝ) * length := by dsimp only [length]; linarith only [lower]
  have scaled := centralOrdinary_markedVolume_preserveTwin lower
  let correction := 2 * exp (-((3 / 32) * length) / 2) / ((3 / 32) * length)
  have nonnegative : 0 ≤ correction := by positivity
  change (0.741 : ℝ) * (1 - correction) ≤ _
  change 2 * exp (-eulerMascheroniConstant) * infiniteTwinProduct *
    (1 - max correction 0.000222) ≤ _ at scaled
  rcases le_or_gt correction 0.000222 with small | large
  · rw [max_eq_right small] at scaled
    have compare := mul_le_mul_of_nonneg_right centralOrdinary_eulerConstant_lower (by norm_num : 0 ≤ (1 - 0.000222 : ℝ))
    linarith only [scaled, compare, nonnegative]
  · rw [max_eq_left large.le] at scaled
    by_cases proper : correction ≤ 1
    · have compare := mul_le_mul_of_nonneg_right
        ((by norm_num : (0.741 : ℝ) ≤ 0.74126).trans centralOrdinary_eulerConstant_lower)
        (sub_nonneg.mpr proper)
      exact compare.trans scaled
    · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith only [proper])).trans
        (mul_nonneg positive.le (ordinaryPrimeVolumeBefore_pos _).le)

/-- The stronger volume for the ordinary Selberg denominator from the
second central interval onward. -/
theorem centralOrdinary_markedVolume_ge_7403 [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 108 ≤ log (N : ℝ)) :
    let length := log (N : ℝ)
    (0.7403 : ℝ) / ((3 / 32) * length) ≤ ordinaryPrimeVolumeBefore (exp ((3 / 32) * length)) := by
  intro length
  have large : (81 / 8 : ℝ) ≤ (3 / 32) * length := by dsimp only [length]; linarith only [lower]
  have positive : 0 < (3 / 32 : ℝ) * length := (by norm_num : (0 : ℝ) < 81 / 8).trans_le large
  have at108 : (157 : ℝ) ≤ exp (81 / 16) := by
    have bound := (ordinaryRationalExp_sound (argument := (81 / 16 : ℚ)) (scale := 6) (terms := 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at bound
    linarith only [bound]
  have exponential : (157 : ℝ) ≤ exp (((3 / 32 : ℝ) * length) / 2) :=
    at108.trans (exp_le_exp.mpr (by linarith only [large]))
  have eta : upperSwitchEulerError length ≤ 0.00127 := by
    unfold upperSwitchEulerError
    apply max_le _ (by norm_num)
    rw [show -((3 / 32 : ℝ) * length) / 2 = -(((3 / 32) * length) / 2) by ring,
      exp_neg, ← div_eq_mul_inv, div_div]
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0 : ℝ) < 157 * (81 / 8))
      (mul_le_mul exponential large (by norm_num) (exp_pos _).le)).trans (by norm_num)
  have scaled := centralOrdinary_markedVolume_preserveTwin (N := N) (by linarith only [lower])
  apply (div_le_iff₀ positive).mpr
  calc
    _ ≤ (0.74126 : ℝ) * (1 - 0.00127) := by norm_num
    _ ≤ _ := mul_le_mul centralOrdinary_eulerConstant_lower (sub_le_sub_left eta 1)
      (by norm_num) (mul_nonneg (by positivity) Manuscript.oddPrime_product_pos.le)
    _ ≤ _ := scaled.trans_eq (mul_comm _ _)

/-- The analytic cutoff lands above the smaller fixed Euler error by
the late-central subdivision. -/
theorem centralOrdinary_markedVolume_ge_74109 [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 160 ≤ log (N : ℝ)) :
    let length := log (N : ℝ)
    (0.74109 : ℝ) / ((3 / 32) * length) ≤ ordinaryPrimeVolumeBefore (exp ((3 / 32) * length)) := by
  intro length
  have large : (15 : ℝ) ≤ (3 / 32) * length := by dsimp only [length]; linarith only [lower]
  have positive : 0 < (3 / 32 : ℝ) * length := (by norm_num : (0 : ℝ) < 15).trans_le large
  have at160 : (1000 : ℝ) ≤ exp (15 / 2) := by
    have bound := (ordinaryRationalExp_sound (argument := (15 / 2 : ℚ)) (scale := 8) (terms := 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at bound
    linarith only [bound]
  have exponential : (1000 : ℝ) ≤ exp (((3 / 32 : ℝ) * length) / 2) :=
    at160.trans (exp_le_exp.mpr (by linarith only [large]))
  have eta : upperSwitchEulerError length ≤ 0.000222 := by
    unfold upperSwitchEulerError
    apply max_le _ (by norm_num)
    rw [show -((3 / 32 : ℝ) * length) / 2 = -(((3 / 32) * length) / 2) by ring,
      exp_neg, ← div_eq_mul_inv, div_div]
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0 : ℝ) < 1000 * 15)
      (mul_le_mul exponential large (by norm_num) (exp_pos _).le)).trans (by norm_num)
  have scaled := centralOrdinary_markedVolume_preserveTwin (N := N) (by linarith only [lower])
  apply (div_le_iff₀ positive).mpr
  calc
    _ ≤ (0.74126 : ℝ) * (1 - 0.000222) := by norm_num
    _ ≤ _ := mul_le_mul centralOrdinary_eulerConstant_lower (sub_le_sub_left eta 1)
      (by norm_num) (mul_nonneg (by positivity) Manuscript.oddPrime_product_pos.le)
    _ ≤ _ := scaled.trans_eq (mul_comm _ _)

#print axioms centralOrdinary_twin_lower
#print axioms centralOrdinary_markedVolumeEuler
#print axioms centralOrdinary_markedVolume_ge_7403
#print axioms centralOrdinary_markedVolume_ge_74109

end
end UnifiedSievePilot
