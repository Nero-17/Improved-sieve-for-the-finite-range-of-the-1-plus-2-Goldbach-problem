import OrdinaryDirectedExp
import OrdinaryTerminal
import RowAssembly

namespace UnifiedSievePilot

open Real Finset
open scoped Classical

noncomputable section

private def terminalSurvival (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) - 1)

private theorem terminalSurvival_pos {p : ℕ} (above : 2 < p) : 0 < terminalSurvival p := by
  have realAbove : (2 : ℝ) < p := by exact_mod_cast above
  unfold terminalSurvival
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

private theorem terminalSurvival_le_one {p : ℕ} (above : 2 < p) : terminalSurvival p ≤ 1 := by
  have realAbove : (2 : ℝ) < p := by exact_mod_cast above
  unfold terminalSurvival
  exact sub_le_self _ (div_nonneg zero_le_one (by linarith))

private def terminalFullPrimes : Finset ℕ := (range 80).filter (fun p => p.Prime ∧ 2 < p)

private theorem terminalFullPrimes_eq :
    terminalFullPrimes = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79} := by
  decide +kernel

private theorem terminalFullPrimes_tail_eq :
    (terminalFullPrimes.filter (fun p => ¬p ≤ 11)) =
      {13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79} := by
  decide +kernel

private theorem terminalFullVolume_certificate :
    (0.16468 : ℝ) ≤ ∏ p ∈ terminalFullPrimes, terminalSurvival p := by
  rw [terminalFullPrimes_eq]
  norm_num [terminalSurvival, Finset.prod_insert]

private theorem terminalTailVolume_certificate :
    (0.16468 / (9 / 32) : ℝ) ≤
      ∏ p ∈ terminalFullPrimes.filter (fun p => ¬p ≤ 11), terminalSurvival p := by
  rw [terminalFullPrimes_tail_eq]
  norm_num [terminalSurvival, Finset.prod_insert]

/-- Exact dependence on the deleted head coordinates is retained in the
four-prime square cost. -/
def terminalSquareHeadVolume (N : ℕ) : ℝ :=
  ∏ p ∈ (sievePrimes N).filter (· ≤ 11), terminalSurvival p

theorem ordinaryPilot_volume_lower {N : ℕ} (left : (4643 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 4667 / 100) :
    ((N : ℝ) / 6) * 0.16468 ≤ sieveScale N := by
  have cutoff := (ordinaryPilot_primeCutoff left right).2
  have subset : sievePrimes N ⊆ terminalFullPrimes := by
    intro p member
    obtain ⟨pRange, prime, above, _⟩ := mem_filter.mp member
    have pBelow : p ≤ ⌊exp ((3 / 32) * log (N : ℝ))⌋₊ :=
      Nat.le_of_lt_succ (mem_range.mp pRange)
    have floorBound := (Nat.floor_lt (exp_pos _).le).mpr (show exp ((3 / 32) * log (N : ℝ)) < (80 : ℕ) by
      exact_mod_cast cutoff)
    exact mem_filter.mpr ⟨mem_range.mpr (pBelow.trans_lt floorBound), prime, above⟩
  have comparison := Finset.prod_le_prod_of_subset_of_le_one₀ subset
    (fun p member => (terminalSurvival_pos (mem_filter.mp member).2.2).le)
    (fun p member _ => terminalSurvival_le_one (mem_filter.mp member).2.2)
  unfold sieveScale
  exact mul_le_mul_of_nonneg_left (terminalFullVolume_certificate.trans comparison) (by positivity)

theorem ordinaryPilot_squareHeadScale_le {N : ℕ} (left : (4643 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ 4667 / 100) :
    ((N : ℝ) / 6) * terminalSquareHeadVolume N ≤ ((9 / 32) / 0.16468) * sieveScale N := by
  have cutoff := (ordinaryPilot_primeCutoff left right).2
  let tail := (sievePrimes N).filter (fun p => ¬p ≤ 11)
  have subset : tail ⊆ terminalFullPrimes.filter (fun p => ¬p ≤ 11) := by
    intro p member
    obtain ⟨support, outside⟩ := mem_filter.mp member
    obtain ⟨pRange, prime, above, _⟩ := mem_filter.mp support
    have pBelow : p ≤ ⌊exp ((3 / 32) * log (N : ℝ))⌋₊ :=
      Nat.le_of_lt_succ (mem_range.mp pRange)
    have floorBound := (Nat.floor_lt (exp_pos _).le).mpr (show exp ((3 / 32) * log (N : ℝ)) < (80 : ℕ) by
      exact_mod_cast cutoff)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (pBelow.trans_lt floorBound), prime, above⟩, outside⟩
  have comparison := Finset.prod_le_prod_of_subset_of_le_one₀ subset
    (fun p member => (terminalSurvival_pos (mem_filter.mp (mem_filter.mp member).1).2.2).le)
    (fun p member _ => terminalSurvival_le_one (mem_filter.mp (mem_filter.mp member).1).2.2)
  have tailBound := terminalTailVolume_certificate.trans comparison
  have headPositive : 0 ≤ ((N : ℝ) / 6) * terminalSquareHeadVolume N := by
    apply mul_nonneg (by positivity)
    apply Finset.prod_nonneg
    intro p member
    exact (terminalSurvival_pos (mem_filter.mp (mem_filter.mp member).1).2.2.1).le
  have split : sieveScale N = ((N : ℝ) / 6) * (terminalSquareHeadVolume N * ∏ p ∈ tail, terminalSurvival p) := by
    unfold sieveScale terminalSquareHeadVolume tail
    rw [prod_filter_mul_prod_filter_not]
    rfl
  have productBound := mul_le_mul_of_nonneg_left tailBound headPositive
  rw [split, ← mul_assoc ((N : ℝ) / 6)]
  have bound := (le_div_iff₀ (show (0 : ℝ) < 0.16468 / (9 / 32) by norm_num)).mpr productBound
  exact bound.trans_eq (by ring)

def ordinaryTerminalSquareBudget (length : ℝ) : ℝ :=
  ((9 / 64) * 0.00243 + 12 * exp (-(3 / 10) * length) + 0.22 * exp (-(1 / 5) * length)) / 0.16468

def ordinaryTerminalRestorationBudget (length : ℝ) : ℝ :=
  6 * (36 * length / 0.16468 *
    (exp (-length / 2) + exp (-3 * length / 4) + (length + 1) * exp (-length) +
      1.5 * exp (-(31 / 96) * length) / ((31 / 96) * length)) +
    1.5 * length / 0.16468 * exp (((65 / 192) - 1) * length) * (55 + 2))

private theorem terminalExpNeg_le {argument lower : ℚ} (argumentPositive : 0 ≤ argument)
    (argumentBound : argument ≤ 48) (lowerPositive : 0 < lower)
    (certificate : lower ≤ (ordinaryRationalExp argument 48 16).1) :
    exp (-(argument : ℝ)) ≤ 1 / (lower : ℝ) := by
  have lowerExp := (Rat.cast_le.mpr certificate).trans
    (ordinaryRationalExp_sound argumentPositive argumentBound (by decide) (by decide)).1
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by exact_mod_cast lowerPositive) lowerExp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem terminalPilotExpChecks :
    exp (-(3 / 10) * (46.43 : ℝ)) ≤ 1 / 1120000 ∧
    exp (-(1 / 5) * (46.43 : ℝ)) ≤ 1 / 10785 ∧
    exp (-(46.43 : ℝ) / 2) ≤ 1 / 12080000000 ∧
    exp (-3 * (46.43 : ℝ) / 4) ≤ 1 / 1328000000000000 ∧
    exp (-(46.43 : ℝ)) ≤ 1 / 145900000000000000000 ∧
    exp (-(31 / 96) * (46.43 : ℝ)) ≤ 1 / 3246000 ∧
    exp (((65 / 192) - 1) * (46.43 : ℝ)) ≤ 1 / 21760000000000 := by
  have a := terminalExpNeg_le (argument := 3 / 10 * 46.43) (lower := 1120000)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have b := terminalExpNeg_le (argument := 1 / 5 * 46.43) (lower := 10785)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have c := terminalExpNeg_le (argument := 46.43 / 2) (lower := 12080000000)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have d := terminalExpNeg_le (argument := 3 * 46.43 / 4) (lower := 1328000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have e := terminalExpNeg_le (argument := 46.43) (lower := 145900000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have f := terminalExpNeg_le (argument := 31 / 96 * 46.43) (lower := 3246000)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have g := terminalExpNeg_le (argument := (1 - 65 / 192) * 46.43) (lower := 21760000000000)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at a b c d e f g ⊢
  exact ⟨a, b, c, d, e, f, g⟩

theorem ordinaryPilot_squareThresholds {length : ℝ} (left : (4643 / 100 : ℝ) ≤ length) :
    (10785 : ℝ) ≤ exp (length / 5) ∧ (3246000 : ℝ) ≤ exp ((31 / 96) * length) ∧
      exp (-length / 2) ≤ 1 / 12080000000 := by
  obtain ⟨_, small, half, _, _, long, _⟩ := terminalPilotExpChecks
  have low : (46.43 : ℝ) ≤ length := by linarith only [left]
  have smallAt : exp (-(length / 5)) ≤ 1 / 10785 := by
    exact (exp_le_exp.mpr (by linarith only [low] :
      -(length / 5) ≤ -(1 / 5) * 46.43)).trans small
  have longAt : exp (-((31 / 96) * length)) ≤ 1 / 3246000 := by
    exact (exp_le_exp.mpr (by linarith only [low] :
      -((31 / 96) * length) ≤ -(31 / 96) * 46.43)).trans long
  have compare {a b : ℝ} (_ : 0 < b) (estimate : exp (-a) ≤ 1 / b) : b ≤ exp a := by
    by_contra! tooSmall
    have backwards := one_div_lt_one_div_of_lt (exp_pos a) tooSmall
    rw [exp_neg, ← one_div] at estimate
    exact (not_lt_of_ge estimate) backwards
  exact ⟨compare (by norm_num) smallAt, compare (by norm_num) longAt,
    (exp_le_exp.mpr (by linarith only [low] : -length / 2 ≤ -46.43 / 2)).trans half⟩

theorem ordinaryTerminalBudgets_le {length : ℝ} (left : 46.43 ≤ length) (right : length ≤ 46.67) :
    ordinaryTerminalSquareBudget length ≤ 0.0022641 ∧
      ordinaryTerminalRestorationBudget length ≤ 0.0018919 ∧
      ordinaryTerminalSquareBudget length + ordinaryTerminalRestorationBudget length ≤ 0.004156 := by
  obtain ⟨a, b, c, d, e, f, g⟩ := terminalPilotExpChecks
  have aAt := (exp_le_exp.mpr (by linarith only [left] : -(3 / 10) * length ≤ -(3 / 10) * 46.43)).trans a
  have bAt := (exp_le_exp.mpr (by linarith only [left] : -(1 / 5) * length ≤ -(1 / 5) * 46.43)).trans b
  have cAt := (exp_le_exp.mpr (by linarith only [left] : -length / 2 ≤ -46.43 / 2)).trans c
  have dAt := (exp_le_exp.mpr (by linarith only [left] : -3 * length / 4 ≤ -3 * 46.43 / 4)).trans d
  have eAt := (exp_le_exp.mpr (by linarith only [left] : -length ≤ -46.43)).trans e
  have fAt := (exp_le_exp.mpr (by linarith only [left] : -(31 / 96) * length ≤ -(31 / 96) * 46.43)).trans f
  have gAt := (exp_le_exp.mpr (by linarith only [left] :
      ((65 / 192) - 1) * length ≤ ((65 / 192) - 1) * 46.43)).trans g
  have positive : 0 < length := by linarith only [left]
  have boundExpProduct : (length + 1) * exp (-length) ≤ (46.67 + 1) * (1 / 145900000000000000000) :=
    mul_le_mul (by linarith only [right]) eAt (exp_pos _).le (by norm_num)
  have boundDivideExp : 1.5 * exp (-(31 / 96) * length) / ((31 / 96) * length) ≤
      1.5 * (1 / 3246000) / ((31 / 96) * 46.43) := by
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left fAt (by norm_num))
      (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [left]))
  have sumBound :
      exp (-length / 2) + exp (-3 * length / 4) + (length + 1) * exp (-length) +
        1.5 * exp (-(31 / 96) * length) / ((31 / 96) * length) ≤
      1 / 12080000000 + 1 / 1328000000000000 +
        (46.67 + 1) * (1 / 145900000000000000000) + 1.5 * (1 / 3246000) / ((31 / 96) * 46.43) :=
    add_le_add (add_le_add (add_le_add cAt dAt) boundExpProduct) boundDivideExp
  have firstRestoration := mul_le_mul (show 36 * length / (0.16468 : ℝ) ≤ 36 * 46.67 / 0.16468 by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left right (by norm_num)) (by norm_num))
      sumBound (by positivity) (by norm_num)
  have secondRestoration := mul_le_mul_of_nonneg_right
    (mul_le_mul (show 1.5 * length / (0.16468 : ℝ) ≤ 1.5 * 46.67 / 0.16468 by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left right (by norm_num)) (by norm_num))
      gAt (exp_pos _).le (by norm_num))
    (show (0 : ℝ) ≤ 55 + 2 by norm_num)
  have square : ordinaryTerminalSquareBudget length ≤ 0.0022641 := by
    unfold ordinaryTerminalSquareBudget
    rw [add_comm ((9 / 64 : ℝ) * 0.00243) (12 * exp (-(3 / 10) * length))]
    have firstTerm := mul_le_mul_of_nonneg_left aAt (by norm_num : (0 : ℝ) ≤ 12)
    have secondTerm := mul_le_mul_of_nonneg_left bAt (by norm_num : (0 : ℝ) ≤ 0.22)
    have combined := add_le_add (add_le_add_left firstTerm ((9 / 64) * 0.00243)) secondTerm
    refine (div_le_div_of_nonneg_right combined (by norm_num : (0 : ℝ) ≤ 0.16468)).trans ?_
    norm_num
  have restore : ordinaryTerminalRestorationBudget length ≤ 0.0018919 := by
    unfold ordinaryTerminalRestorationBudget
    exact (mul_le_mul_of_nonneg_left (add_le_add firstRestoration secondRestoration)
      (by norm_num : (0 : ℝ) ≤ 6)).trans (by norm_num)
  exact ⟨square, restore, (add_le_add square restore).trans (by norm_num)⟩

theorem ordinaryDirectRestorationBudget_le {N : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (bases : Finset ℕ) (small : (bases.card : ℝ) ≤ sqrt (N : ℝ)) :
    (((N.sqrt : ℝ) + 1) * (log (N : ℝ) / 4)) +
        6 * ((bases.card : ℝ) * (log (N : ℝ) / 4)) ≤
      0.0000003 * sieveScale N := by
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [left]
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthPositive)
  have positiveR : (0 : ℝ) < N := Nat.cast_pos.mpr positive
  have sqrtNat : (N.sqrt : ℝ) ≤ sqrt (N : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [pow_two]
    exact_mod_cast (Nat.le_sqrt.mp (le_refl N.sqrt))
  have sqrtOne : (1 : ℝ) ≤ sqrt (N : ℝ) := by
    simpa only [sqrt_one] using sqrt_le_sqrt (Nat.one_le_cast.mpr positive)
  have base := add_le_add (add_le_add sqrtNat sqrtOne)
    (mul_le_mul_of_nonneg_left small (by norm_num : (0 : ℝ) ≤ 6))
  have draw := mul_le_mul_of_nonneg_right base (div_nonneg lengthPositive.le (by norm_num : (0 : ℝ) ≤ 4))
  have sqrtExp : sqrt (N : ℝ) = exp (log (N : ℝ) / 2) := by
    rw [← log_sqrt positiveR.le, exp_log (sqrt_pos.mpr positiveR)]
  have sqrtAsProduct : (N : ℝ) * exp (-log (N : ℝ) / 2) = sqrt (N : ℝ) := by
    calc
      _ = exp (log (N : ℝ) + -log (N : ℝ) / 2) := by rw [exp_add, exp_log positiveR]
      _ = _ := by rw [sqrtExp]; congr 1; ring
  have atLeft : exp (-log (N : ℝ) / 2) ≤ 1 / 12080000000 := by
    apply (exp_le_exp.mpr ?_).trans terminalPilotExpChecks.2.2.1
    norm_num
    linarith only [left]
  have bound :
      (12 * log (N : ℝ)) * exp (-log (N : ℝ) / 2) ≤ 0.0000003 * 0.16468 := by
    have endpoint := mul_le_mul (mul_le_mul_of_nonneg_left right (by norm_num : (0 : ℝ) ≤ 12))
      atLeft (exp_pos _).le (by norm_num)
    exact endpoint.trans (by norm_num)
  have normal := mul_le_mul_of_nonneg_left (ordinaryPilot_volume_lower left right)
    (show (0 : ℝ) ≤ 0.0000003 by norm_num)
  calc
    _ ≤ 2 * log (N : ℝ) * sqrt (N : ℝ) := by linarith only [draw]
    _ = ((N : ℝ) / 6) * ((12 * log (N : ℝ)) * exp (-log (N : ℝ) / 2)) := by
      conv_lhs => rw [← sqrtAsProduct]
      ring
    _ ≤ ((N : ℝ) / 6) * (0.0000003 * 0.16468) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ ≤ _ := (show _ = 0.0000003 * (((N : ℝ) / 6) * 0.16468) by ring).le.trans normal

#print axioms ordinaryPilot_volume_lower
#print axioms ordinaryPilot_squareHeadScale_le
#print axioms ordinaryTerminalBudgets_le
#print axioms ordinaryDirectRestorationBudget_le

end
end UnifiedSievePilot
