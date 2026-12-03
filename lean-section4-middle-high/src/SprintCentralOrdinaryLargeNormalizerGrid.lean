import SprintCentralOrdinaryLargeNormalizerMass
import OrdinaryDirectedLog

namespace UnifiedSievePilot

open Finset Real

structure CentralLargeNormalizerCell where
  right : ℕ
  heightTicks : ℕ
  cutoff : ℕ
  ticks : ℕ
  count : ℕ

structure CentralLargeNormalizerCursor where
  previous : ℕ
  cutoff : ℕ
  ticks : ℕ
  count : ℕ
  left : ℕ
  deriving DecidableEq

def CentralLargeNormalizerCursor.next (before : CentralLargeNormalizerCursor)
    (cell : CentralLargeNormalizerCell) : CentralLargeNormalizerCursor :=
  ⟨before.left, cell.cutoff, cell.ticks, cell.count, cell.right⟩

def CentralLargeNormalizerCursor.Legal (cursor : CentralLargeNormalizerCursor) : Prop :=
  CentralLargeNormalizerState cursor.previous cursor.cutoff cursor.ticks cursor.count

private def centralLargeLog (n : ℕ) : ℚ × ℚ := ordinaryRationalLog n (Nat.log2 n) 9

private def centralLargeLogRadiusFactor : ℚ × ℚ := ordinaryRationalLogStep 146 100 9

private theorem centralLargeLog_sound {n : ℕ} (checked : 2 ^ n.log2 ≤ n) :
    ((centralLargeLog n).1 : ℝ) ≤ log (n : ℝ) ∧
      log (n : ℝ) ≤ ((centralLargeLog n).2 : ℝ) :=
  ordinaryRationalLog_sound checked 9

def centralLargeNormalizerCellChecked (before : CentralLargeNormalizerCursor)
    (cell : CentralLargeNormalizerCell) : Bool :=
  decide (before.previous ≤ before.left ∧ before.cutoff ≤ cell.cutoff ∧ 9000 ≤ cell.heightTicks) &&
  decide (2 ^ before.left.log2 ≤ before.left ∧ 2 ^ cell.right.log2 ≤ cell.right ∧
    2 ^ cell.cutoff.log2 ≤ cell.cutoff ∧ 2 ^ cell.heightTicks.log2 ≤ cell.heightTicks) &&
  decide (cell.ticks = before.ticks + centralLargeNormalizerReciprocalTicks
    (centralLargeNormalizerNewIndices before.previous before.cutoff before.left cell.cutoff)) &&
  decide (cell.count = before.count + (centralLargeNormalizerNewIndices before.previous before.cutoff
    before.left cell.cutoff).card) &&
  let height := (cell.heightTicks : ℚ) / 100
  let lowerLogHeight := (centralLargeLog cell.heightTicks).1 - (centralLargeLog 100).2
  let upperLogHeight := (centralLargeLog cell.heightTicks).2 - (centralLargeLog 100).1
  (decide (cell.heightTicks = 9000) ||
    decide ((19 / 160 : ℚ) * height + centralLargeLogRadiusFactor.2 - lowerLogHeight / 2 <
      (centralLargeLog before.left).1)) &&
  decide ((centralLargeLog cell.cutoff).2 ≤ (3 / 32 : ℚ) * height) &&
  decide (2 * (centralLargeLog cell.right).2 + upperLogHeight -
    2 * centralLargeLogRadiusFactor.1 - 0.014345 * height ≤
      7.0129 * ((cell.ticks : ℚ) / 10^9 - (cell.count : ℚ) / before.left))

theorem centralLargeNormalizer_logIncrease {a b : ℝ} (aLarge : 90 ≤ a) (ordered : a ≤ b) :
    log b - log a ≤ (b - a) / 90 := by
  have aPositive : 0 < a := by linarith only [aLarge]
  have bPositive := aPositive.trans_le ordered
  have tangent := log_le_sub_one_of_pos (div_pos bPositive aPositive)
  rw [log_div bPositive.ne' aPositive.ne'] at tangent
  calc
    _ ≤ b / a - 1 := tangent
    _ = (b - a) / a := by rw [sub_div, div_self aPositive.ne']
    _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr ordered) (by norm_num) aLarge

/-- The physical radius bound as a function of height gives the correctly
directed cutoff for one grid interval. -/
def CentralLargeNormalizerGeometry (radius length : ℝ) : Prop :=
  log radius ≤ (19 / 160 : ℝ) * length + log 1.46 - log length / 2

def CentralLargeNormalizerPrice (radius length : ℝ) : Prop :=
  2 * log radius + log length - 2 * log (1.46 : ℝ) - 0.014345 * length ≤
    7.0129 * sprintChordSquareNormalizer radius (exp ((3 / 32) * length))

private theorem centralLargeNormalizerCell_sound {before : CentralLargeNormalizerCursor}
    {cell : CentralLargeNormalizerCell} (verified : centralLargeNormalizerCellChecked before cell = true)
    (legal : before.Legal) : (before.next cell).Legal ∧ ∀ {radius length : ℝ},
      90 ≤ length → CentralLargeNormalizerGeometry radius length →
      (before.left : ℝ) ≤ radius → radius ≤ (cell.right : ℝ) → CentralLargeNormalizerPrice radius length := by
  simp only [centralLargeNormalizerCellChecked, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, and_assoc] at verified
  obtain ⟨radiusOrder, cutoffOrder, heightLower, leftDyadic, rightDyadic, cutoffDyadic, heightDyadic,
    ticksExact, countExact, heightGeometry, cutoffCheck, priceCheck⟩ := verified
  have extended : (before.next cell).Legal := centralLargeNormalizerState_extend
    legal radiusOrder cutoffOrder ticksExact countExact
  refine ⟨extended, ?_⟩
  intro radius length lengthLower geometry left right
  let height := ((cell.heightTicks : ℝ) / 100)
  have heightL : 90 ≤ height := by
    have converted : (9000 : ℝ) ≤ cell.heightTicks := by exact_mod_cast heightLower
    unfold height
    linarith only [converted]
  have heightPositive : 0 < height := by linarith only [heightL]
  have ticksPositive : (0 : ℝ) < (cell.heightTicks : ℝ) :=
    Nat.cast_pos.mpr ((by decide : 0 < 9000).trans_le heightLower)
  have heightLog : log height = log (cell.heightTicks : ℝ) - log 100 :=
    log_div ticksPositive.ne' (by norm_num)
  have logHeightLower : (((centralLargeLog cell.heightTicks).1 - (centralLargeLog 100).2 : ℚ) : ℝ) ≤ log height := by
    rw [heightLog, Rat.cast_sub]
    exact sub_le_sub (centralLargeLog_sound heightDyadic).1 (centralLargeLog_sound (n := 100) (by decide)).2
  have logHeightUpper : log height ≤ (((centralLargeLog cell.heightTicks).2 - (centralLargeLog 100).1 : ℚ) : ℝ) := by
    rw [heightLog, Rat.cast_sub]
    exact sub_le_sub (centralLargeLog_sound heightDyadic).2 (centralLargeLog_sound (n := 100) (by decide)).1
  have factorBounds : (centralLargeLogRadiusFactor.1 : ℝ) ≤ log 1.46 ∧
      log 1.46 ≤ (centralLargeLogRadiusFactor.2 : ℝ) := by
    unfold centralLargeLogRadiusFactor
    convert ordinaryRationalLogStep_sound (numerator := 146) (denominator := 100) (by decide) (by decide) 9 using 1 <;> norm_num
  have leftNatPositive : 0 < before.left := (Nat.pow_pos (by decide : 0 < 2)).trans_le leftDyadic
  have leftPositive : (0 : ℝ) < (before.left : ℝ) := Nat.cast_pos.mpr leftNatPositive
  have ordered : height ≤ length := by
    rcases heightGeometry with exactHeight | lowerRadius
    · unfold height
      rw [exactHeight]
      norm_num
      exact lengthLower
    · by_contra! wrong
      have signed := (Rat.cast_lt (K := ℝ)).mpr lowerRadius
      push_cast at signed
      norm_num at signed
      have threshold : (19 / 160 : ℝ) * height + log 1.46 - log height / 2 < log (before.left : ℝ) := by
        have bound := (centralLargeLog_sound leftDyadic).1
        rw [Rat.cast_sub] at logHeightLower
        unfold height at *
        linarith only [signed, bound, factorBounds.2, logHeightLower]
      have growth := centralLargeNormalizer_logIncrease lengthLower wrong.le
      have earlier : (19 / 160 : ℝ) * length + log 1.46 - log length / 2 ≤
          (19 / 160 : ℝ) * height + log 1.46 - log height / 2 := by linarith only [growth, wrong]
      exact (not_lt_of_ge (log_le_log leftPositive left))
        ((show log radius ≤ _ from geometry).trans_lt (earlier.trans_lt threshold))
  have cutoffPositive : (0 : ℝ) < (cell.cutoff : ℝ) :=
    Nat.cast_pos.mpr ((Nat.pow_pos (by decide : 0 < 2)).trans_le cutoffDyadic)
  have cutoffPhysical : (cell.cutoff : ℝ) ≤ exp ((3 / 32) * length) := by
    apply (log_le_iff_le_exp cutoffPositive).mp
    have signed := (Rat.cast_le (K := ℝ)).mpr cutoffCheck
    push_cast at signed
    norm_num at signed
    have bound := (centralLargeLog_sound cutoffDyadic).2
    unfold height at ordered
    linarith only [signed, bound, ordered]
  have actualLower := (centralLargeNormalizerState_bound extended leftNatPositive).trans
    (sprintChordSquareNormalizer_mono leftPositive left cutoffPhysical)
  have logRight := (log_le_log (leftPositive.trans_le left) right).trans (centralLargeLog_sound rightDyadic).2
  have growth := centralLargeNormalizer_logIncrease heightL ordered
  have replacement : log length - 0.014345 * length ≤ log height - 0.014345 * height :=
    by linarith only [growth, ordered]
  have signed := (Rat.cast_le (K := ℝ)).mpr priceCheck
  push_cast at signed
  norm_num at signed
  rw [Rat.cast_sub] at logHeightUpper
  dsimp [CentralLargeNormalizerPrice]
  unfold height at replacement
  change (cell.ticks : ℝ) / 10^9 - (cell.count : ℝ) / before.left ≤
    sprintChordSquareNormalizer radius (exp ((3 / 32) * length)) at actualLower
  linarith only [actualLower, signed, logRight, replacement, logHeightUpper, factorBounds.1]

def centralLargeNormalizerGroupChecked : CentralLargeNormalizerCursor → List CentralLargeNormalizerCell →
    CentralLargeNormalizerCursor → Bool
  | before, [], after => decide (before = after)
  | before, cell :: rest, after => centralLargeNormalizerCellChecked before cell &&
      centralLargeNormalizerGroupChecked (before.next cell) rest after

def CentralLargeNormalizerCursor.Prices (left right : ℕ) : Prop :=
  ∀ {radius length : ℝ}, (left : ℝ) ≤ radius → radius < (right : ℝ) → 90 ≤ length →
    CentralLargeNormalizerGeometry radius length → CentralLargeNormalizerPrice radius length

theorem centralLargeNormalizerGroup_sound {before after : CentralLargeNormalizerCursor}
    {cells : List CentralLargeNormalizerCell} (checked : centralLargeNormalizerGroupChecked before cells after = true)
    (legal : before.Legal) : after.Legal ∧ CentralLargeNormalizerCursor.Prices before.left after.left := by
  induction cells generalizing before with
  | nil =>
    have eq : before = after := by simpa [centralLargeNormalizerGroupChecked] using checked
    subst before
    exact ⟨legal, fun left right _ _ => (not_lt_of_ge left right).elim⟩
  | cons cell cells ih =>
    simp only [centralLargeNormalizerGroupChecked, Bool.and_eq_true] at checked
    have head := centralLargeNormalizerCell_sound checked.1 legal
    have rest := ih checked.2 head.1
    refine ⟨rest.1, ?_⟩
    intro radius length left right lower geometry
    by_cases finite : radius ≤ (cell.right : ℝ)
    · exact head.2 lower geometry left finite
    · exact rest.2 (lt_of_not_ge finite).le right lower geometry

theorem centralLargeNormalizerPrices_join {left middle right : ℕ}
    (first : CentralLargeNormalizerCursor.Prices left middle)
    (second : CentralLargeNormalizerCursor.Prices middle right) :
    CentralLargeNormalizerCursor.Prices left right := by
  intro radius length above below lower geometry
  by_cases leftCell : radius < (middle : ℝ)
  · exact first above leftCell lower geometry
  · exact second (le_of_not_gt leftCell) below lower geometry

#print axioms centralLargeNormalizerGroup_sound

end UnifiedSievePilot
