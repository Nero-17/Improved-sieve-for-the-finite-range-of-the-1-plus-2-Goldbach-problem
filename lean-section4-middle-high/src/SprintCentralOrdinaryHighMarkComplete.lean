import SprintCentralOrdinarySquarePrice
import SprintCentralOrdinaryHighRestore
import SprintCentralVolumeCertified
import ChenSections.EulerGamma

namespace UnifiedSievePilot

open Real Finset ChenSections

noncomputable section

/-- The central marked physical column follows from the certified Selberg
first moment and denominator at the actual cutoff. -/
theorem sprintCentralOrdinaryHighMark_at_volume_level [GeneralizedRiemannHypothesis] {N mark : ℕ}
    {level volumeFloor : ℝ}
    (lengthLower : 90 ≤ log (N : ℝ)) (member : mark ∈ ordinaryPrunedHighMarkIndices N)
    (levelLower : 0.4838 ≤ level) (levelUpper : level ≤ 0.485645)
    (floorPositive : 0 < volumeFloor)
    (volumeLower : volumeFloor / ((3 / 32) * log (N : ℝ)) ≤
      ordinaryPrimeVolumeBefore (exp ((3 / 32) * log (N : ℝ))))
    (bases : Finset ℕ) (primeBases : ∀ p ∈ bases, p.Prime) (basesBound : bases.card ≤ 512)
    (wheel : let length := log (N : ℝ)
      let radius := ordinaryMarkedSquareRadius length mark
      (∑ m ∈ sprintChordSquareSupport radius (exp ((3 / 32) * length)),
        sprintChordSquareCoefficient radius m * sprintChordSquareFactor m) / radius ≤ 0.150175)
    (normalizer : let length := log (N : ℝ)
      (3 / 8 : ℝ) * length * (level + 0.00001 - log (mark : ℝ) / length) /
        (2 * exp eulerMascheroniConstant * volumeFloor) ≤
      sprintChordSquareNormalizer (ordinaryMarkedSquareRadius length mark)
        (exp ((3 / 32) * length))) :
    ordinaryPrunedSievedColumn N mark bases ≤
      (2 * exp eulerMascheroniConstant * (3 / 32) /
        (((mark : ℝ) - 1) * (level - log (mark : ℝ) / log (N : ℝ)))) * sieveScale N := by
  let length := log (N : ℝ)
  let radius := ordinaryMarkedSquareRadius length mark
  let ceiling := exp ((3 / 32) * length)
  let volume := ordinaryPrimeVolumeBefore ceiling
  let mass := sprintChordSquareNormalizer radius ceiling
  let transfer := 2 * exp eulerMascheroniConstant * (3 / 32)
  let original := level - log (mark : ℝ) / length
  let enlarged := level + 0.00001 - log (mark : ℝ) / length
  have number : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthLower)
  have lengthPositive : 0 < length := by dsimp [length]; linarith only [lengthLower]
  have markInfo := (mem_filter.mp (mem_filter.mp member).1).2
  have prime := markInfo.1
  have upper := log_le_log (Nat.cast_pos.mpr prime.pos) markInfo.2.2
  rw [log_exp] at upper
  have ratioUpper : log (mark : ℝ) / length ≤ 65 / 192 := (div_le_iff₀ lengthPositive).mpr upper
  have ratioNN : 0 ≤ log (mark : ℝ) / length := div_nonneg (log_natCast_nonneg _) lengthPositive.le
  have originalPositive : 0 < original := by unfold original; linarith only [ratioUpper, levelLower]
  have enlargedPositive : 0 < enlarged := by unfold enlarged; linarith only [ratioUpper, levelLower]
  have originalUpper : original ≤ 1 := by unfold original; linarith only [ratioNN, levelUpper]
  have enlargedUpper : enlarged ≤ 1 := by unfold enlarged; linarith only [ratioNN, levelUpper]
  have markDenominator : 0 < (mark : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast prime.one_lt)
  have transferPositive : 0 < transfer := by unfold transfer; positivity
  have boundNN : 0 ≤ (transfer / (((mark : ℝ) - 1) * original)) * sieveScale N :=
    mul_nonneg (div_nonneg transferPositive.le (mul_nonneg markDenominator.le originalPositive.le))
      (sieveScale_pos number).le
  by_cases active : mark ∣ N
  · rw [ordinaryPrunedSievedColumn_zero_of_dvd prime active]
    exact boundNN
  have markHigh := lt_of_not_ge (mem_filter.mp member).2
  have geometry := sprintCentralOrdinarySquareRadius_geometry lengthLower markHigh.le markInfo.2.2
  rw [← sprintTailOrdinarySquareRadius_eq lengthPositive prime.pos] at geometry
  have radiusPositive : 0 < radius := (by norm_num : (0 : ℝ) < 200).trans geometry.1
  have physical := sprintCentralOrdinaryMarkedColumn_le_squarePrice lengthLower member active bases primeBases basesBound wheel
  have restore := sprintCentralOrdinaryHigh_restoreSmall lengthLower member
  have volumePositive : 0 < volume := (show 0 < volumeFloor / ((3 / 32) * length) by positivity).trans_le volumeLower
  change (3 / 8 : ℝ) * length * enlarged / (2 * exp eulerMascheroniConstant * volumeFloor) ≤ mass at normalizer
  have massPositive : 0 < mass := (show 0 < (3 / 8 : ℝ) * length * enlarged /
      (2 * exp eulerMascheroniConstant * volumeFloor) by positivity).trans_le normalizer
  have productLower : (3 / 8 : ℝ) * enlarged / transfer ≤ volume * mass := by
    calc
      _ = (volumeFloor / ((3 / 32) * length)) *
          ((3 / 8 : ℝ) * length * enlarged / (2 * exp eulerMascheroniConstant * volumeFloor)) := by
        unfold transfer
        field_simp [lengthPositive.ne', (exp_pos eulerMascheroniConstant).ne', floorPositive.ne']
        <;> ring
      _ ≤ _ := mul_le_mul volumeLower normalizer (by positivity) volumePositive.le
  have mainPrice : ((3 / 8 : ℝ) / volume) * (1 / mass) ≤ transfer / enlarged := by
    calc
      _ = (3 / 8 : ℝ) / (volume * mass) := by ring
      _ ≤ (3 / 8 : ℝ) / ((3 / 8 : ℝ) * enlarged / transfer) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) productLower
      _ = _ := by field_simp [transferPositive.ne', enlargedPositive.ne']
  have margin : transfer / enlarged + 0.000001 ≤ transfer / original := by
    have expanded : enlarged - original = 0.00001 := by unfold enlarged original; ring
    have productUpper : original * enlarged ≤ 1 :=
      (mul_le_mul originalUpper enlargedUpper enlargedPositive.le zero_le_one).trans_eq (by ring)
    have transferLower : (3 / 16 : ℝ) ≤ transfer := by
      unfold transfer
      have gamma : (1 : ℝ) ≤ exp eulerMascheroniConstant := (by norm_num : (1 : ℝ) ≤ 1.78107).trans EulerGamma.exp_gamma_bounds.1.le
      linarith only [gamma]
    have price : (0.000001 : ℝ) ≤ (transfer * 0.00001) / (original * enlarged) := by
      apply (le_div_iff₀ (mul_pos originalPositive enlargedPositive)).mpr
      linarith only [productUpper, transferLower]
    have difference : transfer / original - transfer / enlarged = (transfer * 0.00001) / (original * enlarged) := by
      rw [← expanded]
      field_simp [originalPositive.ne', enlargedPositive.ne']
      <;> ring
    linarith only [price, difference]
  have momentNN : 0 ≤ ∑ m ∈ sprintChordSquareSupport radius ceiling,
      sprintChordSquareCoefficient radius m * sprintChordSquareFactor m :=
    sum_nonneg fun m belongs => mul_nonneg (sprintChordSquareCoefficient_nonneg radiusPositive belongs)
      (sprintChordSquareFactor_pos (mem_filter.mp belongs).2.2.1).le
  let unit := sieveScale N * (1 / ((mark : ℝ) - 1))
  have unitNonnegative : 0 ≤ unit := mul_nonneg (sieveScale_pos number).le (by positivity)
  calc
    _ ≤ unit * (((3 / 8 : ℝ) / volume) * (1 / mass)) + (radius + 1) * (length / 4) := by
      refine physical.trans (add_le_add_left ?_ _)
      dsimp only at physical
      have subtract : 1 / mass - 0.004 * (((∑ m ∈ sprintChordSquareSupport radius ceiling,
          sprintChordSquareCoefficient radius m * sprintChordSquareFactor m) / radius) / mass^2) ≤ 1 / mass :=
        sub_le_self _ (by positivity)
      have pay := mul_le_mul_of_nonneg_left subtract (show 0 ≤ unit * ((3 / 8 : ℝ) / volume) by positivity)
      simpa only [unit, mul_assoc, mul_left_comm] using pay
    _ ≤ unit * (transfer / enlarged) + unit * 0.000001 := add_le_add
      (mul_le_mul_of_nonneg_left mainPrice unitNonnegative) (restore.trans_eq (by unfold unit; ring))
    _ = unit * (transfer / enlarged + 0.000001) := by ring
    _ ≤ unit * (transfer / original) := mul_le_mul_of_nonneg_left margin unitNonnegative
    _ = _ := by unfold unit transfer original length; simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- A physical high column at any central effective level, using the
common normalized cutoff volume. -/
theorem sprintCentralOrdinaryHighMark_at_level [GeneralizedRiemannHypothesis] {N mark : ℕ} {level : ℝ}
    (lengthLower : 90 ≤ log (N : ℝ)) (member : mark ∈ ordinaryPrunedHighMarkIndices N)
    (levelLower : 0.4838 ≤ level) (levelUpper : level ≤ 0.485645)
    (bases : Finset ℕ) (primeBases : ∀ p ∈ bases, p.Prime) (basesBound : bases.card ≤ 512)
    (wheel : let length := log (N : ℝ)
      let radius := ordinaryMarkedSquareRadius length mark
      (∑ m ∈ sprintChordSquareSupport radius (exp ((3 / 32) * length)),
        sprintChordSquareCoefficient radius m * sprintChordSquareFactor m) / radius ≤ 0.150175)
    (normalizer : let length := log (N : ℝ)
      (3 / 8 : ℝ) * length * (level + 0.00001 - log (mark : ℝ) / length) /
        (2 * exp eulerMascheroniConstant * 0.73828125) ≤
      sprintChordSquareNormalizer (ordinaryMarkedSquareRadius length mark)
        (exp ((3 / 32) * length))) :
    ordinaryPrunedSievedColumn N mark bases ≤
      (2 * exp eulerMascheroniConstant * (3 / 32) /
        (((mark : ℝ) - 1) * (level - log (mark : ℝ) / log (N : ℝ)))) * sieveScale N := by
  apply sprintCentralOrdinaryHighMark_at_volume_level lengthLower member levelLower levelUpper
    (by norm_num : (0 : ℝ) < 0.73828125) _ bases primeBases basesBound wheel normalizer
  have cutoff := sprintCentralVolume_cutoff lengthLower
  have compared := (le_div_iff₀ (by norm_num : (0 : ℝ) < 5 / 16)).1 cutoff
  refine (le_trans ?_ compared)
  have logPositive : 0 < log (N : ℝ) := by linarith only [lengthLower]
  field_simp [logPositive.ne'] <;> norm_num

/-- The common central physical column at the original square level. -/
theorem sprintCentralOrdinaryHighMark_of_normalizer [GeneralizedRiemannHypothesis] {N mark : ℕ}
    (lengthLower : 90 ≤ log (N : ℝ)) (member : mark ∈ ordinaryPrunedHighMarkIndices N)
    (bases : Finset ℕ) (primeBases : ∀ p ∈ bases, p.Prime) (basesBound : bases.card ≤ 512)
    (wheel : let length := log (N : ℝ)
      let radius := ordinaryMarkedSquareRadius length mark
      (∑ m ∈ sprintChordSquareSupport radius (exp ((3 / 32) * length)),
        sprintChordSquareCoefficient radius m * sprintChordSquareFactor m) / radius ≤ 0.150175)
    (normalizer : let length := log (N : ℝ)
      (3 / 8 : ℝ) * length * (0.48381 - log (mark : ℝ) / length) /
        (2 * exp eulerMascheroniConstant * 0.73828125) ≤
      sprintChordSquareNormalizer (ordinaryMarkedSquareRadius length mark)
        (exp ((3 / 32) * length))) :
    ordinaryPrunedSievedColumn N mark bases ≤
      (2 * exp eulerMascheroniConstant * (3 / 32) /
        (((mark : ℝ) - 1) * (0.4838 - log (mark : ℝ) / log (N : ℝ)))) * sieveScale N := by
  apply sprintCentralOrdinaryHighMark_at_level lengthLower member le_rfl (by norm_num)
    bases primeBases basesBound wheel
  norm_num at normalizer ⊢
  exact normalizer

#print axioms sprintCentralOrdinaryHighMark_at_volume_level
#print axioms sprintCentralOrdinaryHighMark_at_level
#print axioms sprintCentralOrdinaryHighMark_of_normalizer

end
end UnifiedSievePilot
