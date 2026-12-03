import SprintCentralSievePrimeCount
import SprintCentralVolumeTicks

namespace UnifiedSievePilot

open Finset Real ChenSections

noncomputable section

private def centralOrdinary_primeCellLog (right : ℕ) : ℚ :=
  (ordinaryRationalLog right 10 10).2

private def centralOrdinary_primeCellCheck (left right : ℕ) : Bool :=
  decide
    ((((centralVolumePrimePrefix right).length + 1 : ℕ) : ℚ) ≤
      (left : ℚ) / centralOrdinary_primeCellLog right * (1 + 1.5 / centralOrdinary_primeCellLog right))

private theorem centralOrdinary_primeCellCount {left right : ℕ} {x : ℝ}
    (leftLarge : 2000 ≤ left) (ordered : left ≤ right) (rightSmall : right ≤ 4000)
    (checked : centralOrdinary_primeCellCheck left right = true) (lower : (left : ℝ) ≤ x) (upper : x ≤ (right : ℝ)) :
    (((Icc 0 ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ x / log x * (1 + 1.5 / log x) := by
  classical
  have rightLarge : 2000 ≤ right := leftLarge.trans ordered
  have covers : right * right ≤ PsiFinite.baseCover := (Nat.mul_le_mul rightSmall rightSmall).trans (by decide +kernel)
  have prefixEq : insert 2 (centralVolumePrimePrefix right).toFinset = (Icc 0 right).filter Nat.Prime := by
    ext p
    simp only [mem_insert, List.mem_toFinset, centralVolumePrimePrefix_mem covers,
      mem_filter, mem_Icc, zero_le, true_and]
    constructor
    · rintro (rfl | ⟨prime, _, bounded⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨bounded, prime⟩
    · rintro ⟨bounded, prime⟩
      rcases eq_or_lt_of_le prime.two_le with equal | above
      · exact Or.inl equal.symm
      · exact Or.inr ⟨prime, above, bounded⟩
  have p2 : 2 ∉ (centralVolumePrimePrefix right).toFinset := by
    simp [centralVolumePrimePrefix_mem covers]
  have prefixCard : ((Icc 0 right).filter Nat.Prime).card = (centralVolumePrimePrefix right).length + 1 := by
    rw [← prefixEq, card_insert_of_notMem p2,
      List.toFinset_card_of_nodup (centralVolumePrimePrefix_nodup right)]
  have xPositive : 0 < x := by
    have cast : (2000 : ℝ) ≤ left := by exact_mod_cast leftLarge
    linarith only [cast, lower]
  have logPositive : 0 < log x := by
    have cast : (2000 : ℝ) ≤ left := by exact_mod_cast leftLarge
    exact log_pos (by linarith only [cast, lower])
  have maxLog : log x ≤ (centralOrdinary_primeCellLog right : ℝ) :=
    (log_le_log xPositive upper).trans
      (ordinaryRationalLog_sound (input := right) (scale := 10)
        ((by decide : 2^10 ≤ 2000).trans rightLarge) 10).2
  have maxLogPos := logPositive.trans_le maxLog
  have rightCast : ⌊x⌋₊ ≤ right := by
    exact_mod_cast (Nat.floor_le xPositive.le).trans upper
  have subset : ((Icc 0 ⌊x⌋₊).filter Nat.Prime) ⊆ (Icc 0 right).filter Nat.Prime := by
    intro p hp
    obtain ⟨bounded, prime⟩ := mem_filter.mp hp
    have limits := Finset.mem_Icc.mp bounded
    exact mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨limits.1, limits.2.trans rightCast⟩, prime⟩
  have cardBound : (((Icc 0 ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤
      (((Icc 0 right).filter Nat.Prime).card : ℝ) := Nat.cast_le.mpr (card_le_card subset)
  rw [prefixCard] at cardBound
  have rational : (((centralVolumePrimePrefix right).length + 1 : ℕ) : ℚ) ≤
      (left : ℚ) / centralOrdinary_primeCellLog right * (1 + 1.5 / centralOrdinary_primeCellLog right) :=
    decide_eq_true_eq.mp checked
  have transported : (((centralVolumePrimePrefix right).length + 1 : ℕ) : ℝ) ≤
      (left : ℝ) / (centralOrdinary_primeCellLog right : ℝ) *
        (1 + 1.5 / (centralOrdinary_primeCellLog right : ℝ)) := by
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofScientific]
      using (Rat.cast_le (K := ℝ)).mpr rational
  have front := (div_le_div_of_nonneg_right lower maxLogPos.le).trans
    (div_le_div_of_nonneg_left xPositive.le logPositive maxLog)
  have correction : (1 : ℝ) + 1.5 / (centralOrdinary_primeCellLog right : ℝ) ≤ 1 + 1.5 / log x :=
    add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) logPositive maxLog)
  exact cardBound.trans (transported.trans (mul_le_mul front correction (by positivity) (by positivity)))

private def centralOrdinary_primeCellGrid : ℕ → List ℕ → Bool
  | left, [] => left == 4000
  | left, right :: rest =>
    decide (left ≤ right) && decide (right ≤ 4000) &&
      centralOrdinary_primeCellCheck left right && centralOrdinary_primeCellGrid right rest

private theorem centralOrdinary_primeCellGrid_sound {left : ℕ} {rights : List ℕ} {x : ℝ}
    (ready : centralOrdinary_primeCellGrid left rights = true) (anchor : 2000 ≤ left)
    (lower : (left : ℝ) ≤ x) (upper : x < 4000) :
    (((Icc 0 ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ x / log x * (1 + 1.5 / log x) := by
  induction rights generalizing left with
  | nil =>
    have endpoint : left = 4000 := by simpa [centralOrdinary_primeCellGrid] using ready
    subst left
    exact False.elim ((not_lt_of_ge lower) upper)
  | cons right rest recurse =>
    simp only [centralOrdinary_primeCellGrid, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at ready
    obtain ⟨ordered, bounded, checked, further⟩ := ready
    rcases le_or_gt x (right : ℝ) with before | after
    · exact centralOrdinary_primeCellCount anchor ordered bounded checked lower before
    · exact recurse further (anchor.trans ordered) after.le

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem centralOrdinary_primeCellGrid_verified :
    centralOrdinary_primeCellGrid 2000
      [2050,2100,2150,2200,2250,2300,2350,2400,2450,2500,2550,2600,2650,2700,2750,2800,
       2850,2900,2950,3000,3050,3100,3150,3200,3250,3300,3350,3400,3450,3500,3550,3600,
       3650,3700,3750,3800,3850,3900,3950,4000] = true := by
  decide +kernel

/-- Same explicit prime count as the common middle input, with the
finite lower end needed by the physical larger-predecessor split. -/
theorem centralOrdinary_primeCount_from2000 [GeneralizedRiemannHypothesis] {x : ℝ} (lower : 2000 ≤ x) :
    (((Icc 0 ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ x / log x * (1 + 1.5 / log x) := by
  rcases lt_or_ge x 4000 with small | large
  · exact centralOrdinary_primeCellGrid_sound centralOrdinary_primeCellGrid_verified (by decide)
      (by simpa only [Nat.cast_ofNat] using lower) small
  · exact sprintCentralPrimeCount_upper large

#print axioms centralOrdinary_primeCount_from2000

end
end UnifiedSievePilot

