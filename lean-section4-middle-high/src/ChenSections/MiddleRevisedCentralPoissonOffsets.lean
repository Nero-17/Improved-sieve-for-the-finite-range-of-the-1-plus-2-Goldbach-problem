import ChenSections.Section4SpectralVerifierOffset
import ChenSections.MiddleRevisedLongWindowFreeze
import ChenSections.LowerRowProofTrans

namespace ChenSections.MiddleRevised

open Real Finset Section4Spectrum LowerRowProof Zeta23 Zeta23.ThmE DirichletWindowFormula

noncomputable section

/-- An integer-power test certifies a proposed enclosure at a rational exponent. -/
private def fractionalPowerBound (base numerator denominator tick : ℕ) :
    Bound ((base : ℝ)^((numerator : ℝ) / (denominator : ℝ))) where
  lo := (tick : ℚ) / 10^8
  hi := ((tick + 1 : ℕ) : ℚ) / 10^8
  valid := decide (0 < denominator ∧ ((tick : ℚ) / 10^8)^denominator ≤ (base : ℚ)^numerator ∧
    (base : ℚ)^numerator ≤ (((tick + 1 : ℕ) : ℚ) / 10^8)^denominator)
  sound check := by
    obtain ⟨positive, lo, hi⟩ := of_decide_eq_true check
    have denominatorNonzero : (denominator : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
    have power : (((base : ℝ)^((numerator : ℝ) / (denominator : ℝ)))^denominator) =
        (base : ℝ)^numerator := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        div_mul_cancel₀ _ denominatorNonzero, Real.rpow_natCast]
    have lo' : ((((tick : ℚ) / 10^8)^denominator : ℚ) : ℝ) ≤ (((base : ℚ)^numerator : ℚ) : ℝ) :=
      Rat.cast_le.mpr lo
    have hi' : (((base : ℚ)^numerator : ℚ) : ℝ) ≤ (((((tick + 1 : ℕ) : ℚ) / 10^8)^denominator : ℚ) : ℝ) :=
      Rat.cast_le.mpr hi
    have lowerNonneg : 0 ≤ (tick : ℝ) / 10^8 := by positivity
    have upperNonneg : 0 ≤ ((tick : ℝ) + 1) / 10^8 := by positivity
    have actualNonneg : 0 ≤ (base : ℝ)^((numerator : ℝ) / (denominator : ℝ)) := by positivity
    push_cast at lo' hi'
    push_cast
    constructor
    · apply (pow_le_pow_iff_left₀ lowerNonneg actualNonneg positive.ne').mp
      rw [power]
      exact lo'
    · apply (pow_le_pow_iff_left₀ actualNonneg upperNonneg positive.ne').mp
      rw [power]
      exact hi'

/-- The entries are the integer parts of the fractional powers on the 10⁻⁸ grid. -/
private def powersSixFifths : Array ℕ := #[
  0, 100000000, 229739670, 373719281, 527803164, 689864830, 858581448, 1033041213,
  1212573253, 1396661016, 1584893192, 1776933692, 1972502195, 2171360948, 2373305484, 2578157891,
  2785761802, 2995978591, 3208684424, 3423767941, 3641128406, 3860674203, 4082321619, 4305993830,
  4531620054, 4759134846, 4988477498, 5219591521, 5452424211, 5686926266, 5923051457, 6160756339,
  6400000000, 6640743836, 6882951358, 7126588016, 7371621039, 7618019304, 7865753205, 8114794542,
  8365116420, 8616693160, 8869500212, 9123514081, 9378712258, 9635073157, 9892576058, 10151201055,
  10410929003, 10671741479, 10933620739, 11196549676, 11460511792, 11725491158, 11991472388, 12258440612,
  12526381444, 12795280965, 13065125694, 13335902570, 13607598931, 13880202495, 14153701345, 14428083908,
  14703338943]

private def powersThreeHalves : Array ℕ := #[
  0, 100000000, 282842712, 519615242, 800000000, 1118033988, 1469693845, 1852025917,
  2262741699, 2700000000, 3162277660, 3648287269, 4156921938, 4687216658, 5238320341, 5809475019,
  6400000000, 7009279563, 7636753236, 8281907992, 8944271909, 9623408959, 10318914671, 11030412503,
  11757550765, 12500000000, 13257450735, 14029611541, 14816207341, 15616977940, 16431676725, 17260069524,
  18101933598, 18957056733, 19825236442, 20706279240, 21600000000, 22506221362, 23424773211, 24355492193,
  25298221281, 26252809373, 27219110933, 28196985654, 29186298155, 30186917696, 31198717922, 32221576621,
  33255375505, 34300000000, 35355339059, 36421284985, 37497733264, 38584582413, 39681733833, 40789091679,
  41906562731, 43034056281, 44171484014, 45318759912, 46475800154, 47642523023, 48818848818, 50004699779,
  51200000000]

private def sumRangeBound {f : ℕ → ℝ} (enclosure : ∀ n, Bound (f n)) :
    (length : ℕ) → Bound (∑ n ∈ range length, f n)
  | 0 => (Bound.exact 0).transport (by simp)
  | length + 1 =>
      ((sumRangeBound enclosure length).add (enclosure length)).transport (sum_range_succ _ _).symm

private def logNatBound (n : ℕ) : Bound (log (n : ℝ)) :=
  (Bound.logarithm (n : ℚ)).transport (by simp)

private def eulerNumeratorTerm (numerator denominator : ℕ) (table : Array ℕ) (n : ℕ) :
    Bound (log n / (n : ℝ)^((numerator : ℝ) / (denominator : ℝ))) :=
  if zero : n = 0 then (Bound.exact 0).transport (by simp [zero])
  else ((logNatBound n).divPos (fractionalPowerBound n numerator denominator (table[n]?.getD 0))).round

private def eulerDenominatorTerm (numerator denominator : ℕ) (numeratorPositive : 0 < numerator)
    (denominatorPositive : 0 < denominator) (table : Array ℕ) (n : ℕ) :
    Bound (1 / (n : ℝ)^((numerator : ℝ) / (denominator : ℝ))) :=
  if zero : n = 0 then (Bound.exact 0).transport (by
    have exponentPositive : 0 < (numerator : ℝ) / (denominator : ℝ) := by positivity
    simp [zero, Real.zero_rpow exponentPositive.ne'])
  else (fractionalPowerBound n numerator denominator (table[n]?.getD 0)).invPos.round

private def tailPowerBound (base numerator denominator tick : ℕ) (ordered : denominator < numerator)
    (positive : 0 < denominator) :
    Bound ((base : ℝ)^(1 - (numerator : ℝ) / (denominator : ℝ))) :=
  (fractionalPowerBound base (numerator - denominator) denominator tick).invPos.transport (by
    have denominatorNonzero : (denominator : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
    rw [one_div, ← Real.rpow_neg (Nat.cast_nonneg _)]
    congr 1
    rw [Nat.cast_sub ordered.le]
    field_simp
    ring)

private def offsetBound (numerator denominator : ℕ) (ordered : denominator < numerator)
    (positive : 0 < denominator) (table : Array ℕ) (tail64 tail65 : ℕ) :
    Bound (poissonOffset ((numerator : ℝ) / (denominator : ℝ))
      (logarithmCeiling ((numerator : ℝ) / (denominator : ℝ)) /
        zetaFloor ((numerator : ℝ) / (denominator : ℝ)))) := by
  let σ : ℚ := numerator / (denominator : ℚ)
  let sigmaMinusOne : Bound ((numerator : ℝ) / (denominator : ℝ) - 1) :=
    (Bound.exact (σ - 1)).transport (by simp [σ])
  let invSquare : Bound (1 / ((numerator : ℝ) / (denominator : ℝ) - 1)^2) :=
    (Bound.exact (1 / (σ - 1)^2)).transport (by simp [σ])
  let numeratorBound :=
    (sumRangeBound (eulerNumeratorTerm numerator denominator table) 65).add
      ((tailPowerBound 64 numerator denominator tail64 ordered positive).mul
        (((logNatBound 64).divPos sigmaMinusOne).add invSquare))
  let denominatorBound :=
    (sumRangeBound (eulerDenominatorTerm numerator denominator (by omega) positive table) 65).add
      ((tailPowerBound 65 numerator denominator tail65 ordered positive).divPos sigmaMinusOne)
  let gamma : Bound (1 / (3 * ((numerator : ℝ) / (denominator : ℝ))^2)) :=
    (Bound.exact (1 / (3 * σ^2))).transport (by simp [σ])
  let piLog : Bound (log (6.28 : ℝ)) := (Bound.logarithm 6.28).transport (by norm_num)
  let result := (((Bound.exact 2).mul (numeratorBound.divPos denominatorBound)).add gamma).sub piLog
  exact result.transport (by
    simp only [poissonOffset, logarithmCeiling, zetaFloor, Nat.cast_ofNat, Rat.cast_ofNat])

private theorem bound_valid_le {x : ℝ} (bound : Bound x) (upper : ℚ)
    (valid : bound.valid = true) (comparison : bound.hi ≤ upper) : x ≤ (upper : ℝ) :=
  ((bound.sound valid).2).trans (Rat.cast_le.mpr comparison)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem central_poissonOffset_seven_tenths_le :
    poissonOffset (6 / 5) (logarithmCeiling (6 / 5) / zetaFloor (6 / 5)) ≤ 7.322 := by
  let bound := offsetBound 6 5 (by decide) (by decide) powersSixFifths 229739670 230453161
  have estimate := bound_valid_le bound 7.322 (by decide +kernel) (by decide +kernel)
  norm_num at estimate ⊢
  exact estimate

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem central_poissonOffset_one_le :
    poissonOffset (3 / 2) (logarithmCeiling (3 / 2) / zetaFloor (3 / 2)) ≤ 1.326 := by
  let bound := offsetBound 3 2 (by decide) (by decide) powersThreeHalves 800000000 806225774
  have estimate := bound_valid_le bound 1.326 (by decide +kernel) (by decide +kernel)
  norm_num at estimate ⊢
  exact estimate

theorem central_poisson_seven_tenths [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (conductor : 1 < q) (primitive : χ.IsPrimitive) (height : ℝ) :
    let zeros := LZeros (LSeam_of conductor primitive)
    Summable (fun ρ : zeros.carrier => (zeros.mult ρ : ℝ) * Section4Spectrum.poissonKernel (7 / 10) (ρ.val.im - height)) ∧
      (∑' ρ : zeros.carrier, (zeros.mult ρ : ℝ) * Section4Spectrum.poissonKernel (7 / 10) (ρ.val.im - height)) ≤
        (log q + log (4 + |height|) + 7.322) / 2 := by
  have bound := verifier_poisson χ conductor primitive
    (show (7 / 10 : ℚ) ∈ verifierWidths by simp [verifierWidths]) height
  have castWidth : ((7 / 10 : ℚ) : ℝ) = 7 / 10 := by norm_num
  rw [castWidth, show (7 / 10 : ℝ) + 1 / 2 = 6 / 5 by norm_num] at bound
  exact ⟨bound.1, bound.2.trans (div_le_div_of_nonneg_right
    (add_le_add le_rfl central_poissonOffset_seven_tenths_le) (by norm_num))⟩

theorem central_poisson_one [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (conductor : 1 < q) (primitive : χ.IsPrimitive) (height : ℝ) :
    let zeros := LZeros (LSeam_of conductor primitive)
    Summable (fun ρ : zeros.carrier => (zeros.mult ρ : ℝ) * Section4Spectrum.poissonKernel 1 (ρ.val.im - height)) ∧
      (∑' ρ : zeros.carrier, (zeros.mult ρ : ℝ) * Section4Spectrum.poissonKernel 1 (ρ.val.im - height)) ≤
        (log q + log (4 + |height|) + 1.326) / 2 := by
  have bound := verifier_poisson χ conductor primitive (show (1 : ℚ) ∈ verifierWidths by
    simp [verifierWidths]) height
  rw [Rat.cast_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at bound
  exact ⟨bound.1, bound.2.trans (div_le_div_of_nonneg_right
    (add_le_add le_rfl central_poissonOffset_one_le) (by norm_num))⟩

section CentralFees

open Section4Spectrum.Window

/-- Logarithm bounds for the ratios occurring in the frozen window fees. -/
private def tightLogarithm (q : ℚ) : Bound (log (q : ℝ)) :=
  let x := (q - 1) / (q + 1)
  let polynomial : ℚ := 2 * ∑ i ∈ range 40, x^(2 * i + 1) / (2 * i + 1)
  let remainder : ℚ := 2 * x^81 / (1 - x^2)
  Bound.round {
    lo := polynomial
    hi := polynomial + remainder
    valid := decide (0 ≤ x ∧ x < 1 ∧ (1 + x) / (1 - x) = q)
    sound check := by
      obtain ⟨nonneg, small, equal⟩ := of_decide_eq_true check
      have xNonneg : 0 ≤ (x : ℝ) := Rat.cast_nonneg.mpr nonneg
      have xLt : (x : ℝ) < 1 := by simpa only [Rat.cast_one] using
        (Rat.cast_lt.mpr small : (x : ℝ) < ((1 : ℚ) : ℝ))
      have lower := Real.sum_range_le_log_div xNonneg xLt 40
      have upper := Real.log_div_le_sum_range_add xNonneg xLt 40
      have castEqual := congrArg (fun r : ℚ => (r : ℝ)) equal
      push_cast at castEqual
      rw [castEqual] at lower upper
      dsimp only [polynomial, remainder]
      push_cast
      norm_num only [Nat.reduceMul, Nat.reduceAdd] at upper
      constructor
      · linarith only [lower]
      · rw [mul_div_assoc (2 : ℝ) ((x : ℝ)^81) (1 - (x : ℝ)^2)]
        linarith only [upper] }

/-- A fixed Taylor error for an argument in [-1,1]. -/
private def smallExponential (x : ℚ) : Bound (exp (x : ℝ)) :=
  let polynomial : ℚ := ∑ i ∈ range 22, x^i / i.factorial
  Bound.round {
    lo := polynomial - 2 / 10^21
    hi := polynomial + 2 / 10^21
    valid := decide (-1 ≤ x ∧ x ≤ 1)
    sound check := by
      obtain ⟨left, right⟩ := of_decide_eq_true check
      have absBound : |(x : ℝ)| ≤ 1 := abs_le.mpr ⟨by exact_mod_cast left, by exact_mod_cast right⟩
      have power : |(x : ℝ)|^22 ≤ 1 := (pow_le_pow_left₀ (abs_nonneg _) absBound 22).trans_eq (one_pow _)
      have approximation := Real.exp_bound (n := 22) absBound (by decide)
      have remainder : |(x : ℝ)|^22 * ((Nat.succ 22 : ℝ) / ((Nat.factorial 22 : ℝ) * 22)) ≤ 2 / 10^21 := by
        norm_num [Nat.factorial]
        linarith only [power]
      have error := abs_le.mp (approximation.trans remainder)
      dsimp only [polynomial]
      push_cast
      constructor <;> linarith only [error.1, error.2] }

private def tightExponential (q : ℚ) : Bound (exp (q : ℝ)) :=
  let base := smallExponential (q / 32)
  Bound.round {
    lo := base.lo^32
    hi := base.hi^32
    valid := base.valid && decide (0 ≤ base.lo)
    sound check := by
      obtain ⟨valid, positive⟩ := Bool.and_eq_true_iff.mp check
      have baseBounds := base.sound valid
      have identity : exp (q : ℝ) = (exp ((q / 32 : ℚ) : ℝ))^32 := by
        rw [← exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [identity]
      push_cast at baseBounds
      push_cast
      exact ⟨pow_le_pow_left₀ (Rat.cast_nonneg.mpr (of_decide_eq_true positive)) baseBounds.1 32,
        pow_le_pow_left₀ (exp_pos _).le baseBounds.2 32⟩ }

private def expLogTwoBound (coefficient : ℚ) : Bound (exp ((coefficient : ℝ) * log 2)) :=
  let logarithm : Bound (log (2 : ℝ)) := (tightLogarithm 2).transport (by norm_num)
  let upper := tightExponential (coefficient * logarithm.lo)
  {
    lo := 0
    hi := upper.hi
    valid := (logarithm.valid && upper.valid) && decide (coefficient ≤ 0)
    sound check := by
      simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at check
      have exponent := mul_le_mul_of_nonpos_left (logarithm.sound check.1.1).1
        (show (coefficient : ℝ) ≤ 0 by exact_mod_cast check.2)
      have upperBound := (upper.sound check.1.2).2
      change exp ((coefficient * logarithm.lo : ℚ) : ℝ) ≤ _ at upperBound
      push_cast at upperBound
      exact ⟨by simpa only [Rat.cast_zero] using (exp_pos ((coefficient : ℝ) * log 2)).le,
        (exp_le_exp.mpr exponent).trans upperBound⟩ }

private def endpointFeeBound (coefficient x : ℚ) :
    Bound (Section4Windows.endpointError (coefficient : ℝ) (x : ℝ)) :=
  ((((Bound.exact coefficient).mul (tightExponential (-x / 4))).add
    ((Bound.exact 0.36).mul (tightExponential (-x / 2)))).divPos (Bound.exact x)).transport (by
      unfold Section4Windows.endpointError
      push_cast
      norm_num)

private def higherExponentBound (left : ℚ) (split k : ℕ) (degree : 3 ≤ k) :
    Bound (exponentFee (left : ℝ) k) := by
  let selected : ℝ := if k ≤ split then (left : ℝ) / (k : ℝ) else log 2
  have kReal : (3 : ℝ) ≤ k := by exact_mod_cast degree
  have kNonzero : (k : ℝ) ≠ 0 := by linarith
  let first : Bound (exp (-((k : ℝ) / 2) * selected)) :=
    if small : k ≤ split then (tightExponential (-left / 2)).transport (by
      rw [show selected = (left : ℝ) / (k : ℝ) by simp [selected, small]]
      congr 1
      push_cast
      field_simp [kNonzero])
    else (expLogTwoBound (-((k : ℚ) / 2))).transport (by simp [selected, small])
  let second : Bound (exp ((1 - (k : ℝ) / 2) * selected)) :=
    if small : k ≤ split then (tightExponential ((1 - (k : ℚ) / 2) * (left / k))).transport (by simp [selected, small])
    else (expLogTwoBound (1 - (k : ℚ) / 2)).transport (by simp [selected, small])
  let lowerDenominator : Bound ((k : ℝ) / 2 - 1) :=
    (Bound.exact ((k : ℚ) / 2 - 1)).transport (by simp)
  let degreeBound : Bound (k : ℝ) := (Bound.exact (k : ℚ)).transport (by simp)
  let proposed := ((first.add (second.divPos lowerDenominator)).divPos degreeBound).round
  refine ⟨0, proposed.hi, proposed.valid, fun valid => ⟨?_, ?_⟩⟩
  · simpa only [Rat.cast_zero] using exponentFee_nonneg (left : ℝ) degree
  have selectedLe : selected ≤ max ((left : ℝ) / (k : ℝ)) (log 2) := by
    unfold selected
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine le_trans ?_ (proposed.sound valid).2
  unfold exponentFee
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine add_le_add ?_ (div_le_div_of_nonneg_right ?_ (by linarith))
  · exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left selectedLe (by linarith))
  · exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left selectedLe (by linarith))

private def geometricTailBound : Bound
    ((1 + 2 / (25 / 2 - 1)) * exp (-(25 / 2) * log 2) / (25 * (1 - exp (-log 2 / 2)))) := by
  let power : Bound (exp (-(25 / 2 : ℝ) * log 2)) := (expLogTwoBound (-(25 / 2))).transport (by norm_num)
  let ratio : Bound (exp (-log 2 / 2)) := (expLogTwoBound (-(1 / 2))).transport (by
    congr 1
    push_cast
    ring)
  let scale : Bound (1 + 2 / (25 / 2 - 1) : ℝ) :=
    (Bound.exact (1 + 2 / (25 / 2 - 1))).transport (by norm_num)
  exact ((scale.mul power).divPos ((Bound.exact 25).mul ((Bound.exact 1).sub ratio))).transport (by norm_num)

private def frozenPrimePowerFeeBound (W : Window) (left right : ℚ) (split : ℕ)
    (fixedLeft : W.left = (left : ℝ)) (fixedRight : W.right = (right : ℝ)) : Bound W.primePowerFee := by
  let squareBound := (((tightLogarithm (right / left)).add (endpointFeeBound 0.44 (left / 2))).add
    (endpointFeeBound 0.48 (right / 2))).divPos (Bound.exact 2)
  let higherBound := sumRangeBound (fun j => higherExponentBound left split (j + 3) (by omega)) 22
  exact ((squareBound.add higherBound).add geometricTailBound).transport (by
    unfold primePowerFee
    rw [fixedLeft, fixedRight]
    push_cast
    norm_num)

def centralMWindow (length : ℝ) (lower : 90 ≤ length) : Window where
  left := (3 / 32) * length - 1 / 80
  first := (3 / 32) * length
  last := (17 / 48) * length
  right := (17 / 48) * length + 1
  positive := by linarith
  lower := by linarith
  plateau := by linarith
  upper := by linarith

def centralHWindow (length : ℝ) (lower : 90 ≤ length) : Window where
  left := (31 / 96) * length
  first := (65 / 192) * length
  last := (7 / 12) * length + 1 / 80
  right := (115 / 192) * length + 1 / 80
  positive := by linarith
  lower := by linarith
  plateau := by linarith
  upper := by linarith

def centralKWindow (length : ℝ) (lower : 90 ≤ length) : Window where
  left := (29 / 64) * length + 1 / 160
  first := (29 / 64) * length + 1 / 160 + 1 / 5
  last := (7 / 12) * length + 1 / 80
  right := (115 / 192) * length + 1 / 80
  positive := by linarith
  lower := by linarith
  plateau := by linarith
  upper := by linarith

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
theorem centralM_frozen_primePowerFee_le : (centralMWindow 90 le_rfl).primePowerFee ≤ 0.949071366020 := by
  let bound := frozenPrimePowerFeeBound (centralMWindow 90 le_rfl) 8.425 32.875 12
    (by norm_num [centralMWindow]) (by norm_num [centralMWindow])
  have estimate := bound_valid_le bound 0.949071366020 (by decide +kernel) (by decide +kernel)
  norm_num at estimate ⊢
  exact estimate

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
theorem centralH_frozen_primePowerFee_le : (centralHWindow 90 le_rfl).primePowerFee ≤ 0.314920169473 := by
  let bound := frozenPrimePowerFeeBound (centralHWindow 90 le_rfl) 29.0625 53.91875 24
    (by norm_num [centralHWindow]) (by norm_num [centralHWindow])
  have estimate := bound_valid_le bound 0.314920169473 (by decide +kernel) (by decide +kernel)
  norm_num at estimate ⊢
  exact estimate

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
theorem centralK_frozen_primePowerFee_le : (centralKWindow 90 le_rfl).primePowerFee ≤ 0.140409914895 := by
  let bound := frozenPrimePowerFeeBound (centralKWindow 90 le_rfl) 40.7875 53.91875 24
    (by norm_num [centralKWindow]) (by norm_num [centralKWindow])
  have estimate := bound_valid_le bound 0.140409914895 (by decide +kernel) (by decide +kernel)
  norm_num at estimate ⊢
  exact estimate

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
theorem centralM_frozen105_primePowerFee_le : (centralMWindow 105 (by norm_num)).primePowerFee ≤ 0.875070527335 := by
  let bound := frozenPrimePowerFeeBound (centralMWindow 105 (by norm_num)) 9.83125 38.1875 14
    (by norm_num [centralMWindow]) (by norm_num [centralMWindow])
  have estimate := bound_valid_le bound 0.875070527335 (by decide +kernel) (by decide +kernel)
  norm_num at estimate ⊢
  exact estimate

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
theorem centralH_frozen105_primePowerFee_le : (centralHWindow 105 (by norm_num)).primePowerFee ≤ 0.311619817663 := by
  let bound := frozenPrimePowerFeeBound (centralHWindow 105 (by norm_num)) 33.90625 62.903125 24
    (by norm_num [centralHWindow]) (by norm_num [centralHWindow])
  have estimate := bound_valid_le bound 0.311619817663 (by decide +kernel) (by decide +kernel)
  norm_num at estimate ⊢
  exact estimate

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
theorem centralK_frozen105_primePowerFee_le : (centralKWindow 105 (by norm_num)).primePowerFee ≤ 0.139841990153 := by
  let bound := frozenPrimePowerFeeBound (centralKWindow 105 (by norm_num)) 47.584375 62.903125 24
    (by norm_num [centralKWindow]) (by norm_num [centralKWindow])
  have estimate := bound_valid_le bound 0.139841990153 (by decide +kernel) (by decide +kernel)
  norm_num at estimate ⊢
  exact estimate

private theorem affineRatio_le {initial length a b c d : ℝ} (ordered : initial ≤ length)
    (initialPositive : 0 < c * initial + d) (positive : 0 < c * length + d) (slope : a * d ≤ c * b) :
    (a * length + b) / (c * length + d) ≤ (a * initial + b) / (c * initial + d) := by
  apply (div_le_div_iff₀ positive initialPositive).mpr
  have product := mul_nonneg (sub_nonneg.mpr ordered) (sub_nonneg.mpr slope)
  nlinarith only [product]

theorem centralM_primePowerFee_le_anchor {anchor length : ℝ} (anchorLower : 90 ≤ anchor)
    (ordered : anchor ≤ length) :
    (centralMWindow length (anchorLower.trans ordered)).primePowerFee ≤
      (centralMWindow anchor anchorLower).primePowerFee := by
  apply primePowerFee_le_frozen
  · dsimp [centralMWindow]; linarith only [ordered]
  · dsimp [centralMWindow]; linarith only [ordered]
  · simpa only [centralMWindow, sub_eq_add_neg] using
      (affineRatio_le (a := 17 / 48) (b := 1) (c := 3 / 32) (d := -(1 / 80)) ordered
        (by linarith) (by linarith) (by norm_num))

theorem centralH_primePowerFee_le_anchor {anchor length : ℝ} (anchorLower : 90 ≤ anchor)
    (ordered : anchor ≤ length) :
    (centralHWindow length (anchorLower.trans ordered)).primePowerFee ≤
      (centralHWindow anchor anchorLower).primePowerFee := by
  apply primePowerFee_le_frozen
  · dsimp [centralHWindow]; linarith only [ordered]
  · dsimp [centralHWindow]; linarith only [ordered]
  · simpa only [centralHWindow, add_zero] using
      (affineRatio_le (a := 115 / 192) (b := 1 / 80) (c := 31 / 96) (d := 0) ordered
        (by linarith) (by linarith) (by norm_num))

theorem centralK_primePowerFee_le_anchor {anchor length : ℝ} (anchorLower : 90 ≤ anchor)
    (ordered : anchor ≤ length) :
    (centralKWindow length (anchorLower.trans ordered)).primePowerFee ≤
      (centralKWindow anchor anchorLower).primePowerFee := by
  apply primePowerFee_le_frozen
  · dsimp [centralKWindow]; linarith only [ordered]
  · dsimp [centralKWindow]; linarith only [ordered]
  · exact affineRatio_le ordered (by linarith) (by linarith) (by norm_num)

theorem centralM_primePowerFee_le {length : ℝ} (lower : 90 ≤ length) :
    (centralMWindow length lower).primePowerFee ≤ 0.949071366020 := by
  exact (centralM_primePowerFee_le_anchor le_rfl lower).trans centralM_frozen_primePowerFee_le

theorem centralH_primePowerFee_le {length : ℝ} (lower : 90 ≤ length) :
    (centralHWindow length lower).primePowerFee ≤ 0.314920169473 := by
  exact (centralH_primePowerFee_le_anchor le_rfl lower).trans centralH_frozen_primePowerFee_le

theorem centralK_primePowerFee_le {length : ℝ} (lower : 90 ≤ length) :
    (centralKWindow length lower).primePowerFee ≤ 0.140409914895 := by
  exact (centralK_primePowerFee_le_anchor le_rfl lower).trans centralK_frozen_primePowerFee_le

theorem centralM_prime_difference_le [GeneralizedRiemannHypothesis] {q : ℕ}
    (χ : DirichletCharacter ℂ q) (N : ℕ) {length : ℝ} (lower : 90 ≤ length) (height : ℝ) :
    let W := centralMWindow length lower
    ‖W.mangoldtColumn χ N height - W.primeColumn χ N height‖ ≤ 0.949071366020 := by
  let W := centralMWindow length lower
  exact ((W.prime_difference χ N height).trans (W.prime_power_fee N (by dsimp [W, centralMWindow]; linarith))).trans
    (centralM_primePowerFee_le lower)

theorem centralH_prime_difference_le [GeneralizedRiemannHypothesis] {q : ℕ}
    (χ : DirichletCharacter ℂ q) (N : ℕ) {length : ℝ} (lower : 90 ≤ length) (height : ℝ) :
    let W := centralHWindow length lower
    ‖W.mangoldtColumn χ N height - W.primeColumn χ N height‖ ≤ 0.314920169473 := by
  let W := centralHWindow length lower
  exact ((W.prime_difference χ N height).trans (W.prime_power_fee N (by dsimp [W, centralHWindow]; linarith))).trans
    (centralH_primePowerFee_le lower)

theorem centralK_prime_difference_le [GeneralizedRiemannHypothesis] {q : ℕ}
    (χ : DirichletCharacter ℂ q) (N : ℕ) {length : ℝ} (lower : 90 ≤ length) (height : ℝ) :
    let W := centralKWindow length lower
    ‖W.mangoldtColumn χ N height - W.primeColumn χ N height‖ ≤ 0.140409914895 := by
  let W := centralKWindow length lower
  exact ((W.prime_difference χ N height).trans (W.prime_power_fee N (by dsimp [W, centralKWindow]; linarith))).trans
    (centralK_primePowerFee_le lower)

end CentralFees

#print axioms central_poissonOffset_seven_tenths_le
#print axioms central_poissonOffset_one_le
#print axioms central_poisson_seven_tenths
#print axioms central_poisson_one
#print axioms centralM_prime_difference_le
#print axioms centralH_prime_difference_le
#print axioms centralK_prime_difference_le

end

end ChenSections.MiddleRevised

