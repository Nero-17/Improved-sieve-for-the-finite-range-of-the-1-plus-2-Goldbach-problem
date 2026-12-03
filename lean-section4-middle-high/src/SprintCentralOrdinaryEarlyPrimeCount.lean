import SprintCentralOrdinaryPrimeCount
import SprintCentralVolumeTicks

namespace UnifiedSievePilot

open Finset Real ChenSections

noncomputable section

private def centralEarly_primeCellLog (right : ℕ) : ℚ :=
  (ordinaryRationalLog right 8 10).2

private def centralEarly_primeCellCheck (left right : ℕ) : Bool :=
  decide
    ((((centralVolumePrimePrefix right).length + 1 : ℕ) : ℚ) ≤
      (left : ℚ) / centralEarly_primeCellLog right * (1 + 1.5 / centralEarly_primeCellLog right))

private theorem centralEarly_primeCellCount {left right : ℕ} {x : ℝ}
    (leftLarge : 500 ≤ left) (ordered : left ≤ right) (rightSmall : right ≤ 2000)
    (checked : centralEarly_primeCellCheck left right = true) (lower : (left : ℝ) ≤ x) (upper : x ≤ (right : ℝ)) :
    (((Icc 0 ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ x / log x * (1 + 1.5 / log x) := by
  classical
  have rightLarge : 500 ≤ right := leftLarge.trans ordered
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
    have cast : (500 : ℝ) ≤ left := by exact_mod_cast leftLarge
    linarith only [cast, lower]
  have logPositive : 0 < log x := by
    have cast : (500 : ℝ) ≤ left := by exact_mod_cast leftLarge
    exact log_pos (by linarith only [cast, lower])
  have maxLog : log x ≤ (centralEarly_primeCellLog right : ℝ) :=
    (log_le_log xPositive upper).trans
      (ordinaryRationalLog_sound (input := right) (scale := 8)
        ((by decide : 2^8 ≤ 500).trans rightLarge) 10).2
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
      (left : ℚ) / centralEarly_primeCellLog right * (1 + 1.5 / centralEarly_primeCellLog right) :=
    decide_eq_true_eq.mp checked
  have transported : (((centralVolumePrimePrefix right).length + 1 : ℕ) : ℝ) ≤
      (left : ℝ) / (centralEarly_primeCellLog right : ℝ) *
        (1 + 1.5 / (centralEarly_primeCellLog right : ℝ)) := by
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofScientific]
      using (Rat.cast_le (K := ℝ)).mpr rational
  have front := (div_le_div_of_nonneg_right lower maxLogPos.le).trans
    (div_le_div_of_nonneg_left xPositive.le logPositive maxLog)
  have correction : (1 : ℝ) + 1.5 / (centralEarly_primeCellLog right : ℝ) ≤ 1 + 1.5 / log x :=
    add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) logPositive maxLog)
  exact cardBound.trans (transported.trans (mul_le_mul front correction (by positivity) (by positivity)))

private def centralEarly_primeCellGrid : ℕ → List ℕ → Bool
  | left, [] => left == 2000
  | left, right :: rest =>
    decide (left ≤ right) && decide (right ≤ 2000) &&
      centralEarly_primeCellCheck left right && centralEarly_primeCellGrid right rest

private theorem centralEarly_primeCellGrid_sound {left : ℕ} {rights : List ℕ} {x : ℝ}
    (ready : centralEarly_primeCellGrid left rights = true) (anchor : 500 ≤ left)
    (lower : (left : ℝ) ≤ x) (upper : x < 2000) :
    (((Icc 0 ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ x / log x * (1 + 1.5 / log x) := by
  induction rights generalizing left with
  | nil =>
    have endpoint : left = 2000 := by simpa [centralEarly_primeCellGrid] using ready
    subst left
    exact False.elim ((not_lt_of_ge lower) upper)
  | cons right rest recurse =>
    simp only [centralEarly_primeCellGrid, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at ready
    obtain ⟨ordered, bounded, checked, further⟩ := ready
    rcases le_or_gt x (right : ℝ) with before | after
    · exact centralEarly_primeCellCount anchor ordered bounded checked lower before
    · exact recurse further (anchor.trans ordered) after.le

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem centralEarly_primeCellGrid_verified :
    centralEarly_primeCellGrid 500
      [520,540,560,580,600,620,640,660,680,700,720,740,760,780,800,820,840,860,880,900,920,940,960,980,1000,1020,1040,1060,1080,1100,1120,1140,1160,1180,1200,1220,1240,1260,1280,1300,1320,1340,1360,1380,1400,1420,1440,1460,1480,1500,1520,1540,1560,1580,1600,1620,1640,1660,1680,1700,1720,1740,1760,1780,1800,1820,1840,1860,1880,1900,1920,1940,1960,1980,2000] = true := by
  decide +kernel

/-- Same explicit prime count as the common middle input, with the
finite lower end needed by the early marked predecessor split. -/
theorem centralOrdinary_primeCount_from500 [GeneralizedRiemannHypothesis] {x : ℝ} (lower : 500 ≤ x) :
    (((Icc 0 ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ x / log x * (1 + 1.5 / log x) := by
  rcases lt_or_ge x 2000 with small | large
  · exact centralEarly_primeCellGrid_sound centralEarly_primeCellGrid_verified (by decide)
      (by simpa only [Nat.cast_ofNat] using lower) small
  · exact centralOrdinary_primeCount_from2000 large

#print axioms centralOrdinary_primeCount_from500

end
end UnifiedSievePilot

