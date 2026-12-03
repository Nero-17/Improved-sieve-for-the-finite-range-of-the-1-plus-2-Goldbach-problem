import ChenSections.LowerRowProofInterval
import OrdinaryDirectedExp
import OrdinaryDirectedLog

namespace UnifiedSievePilot

open Finset Real ChenSections.LowerRowProof

noncomputable section

def centralLateAPLengthBound (left right : ℕ) {length : ℝ}
    (first : (left : ℝ) ≤ length) (last : length ≤ (right : ℝ)) : Bound length where
  lo := left
  hi := right
  valid := true
  sound _ := by simpa only [Rat.cast_natCast] using And.intro first last

private def centralLateAPExpPositive (q : ℚ) : ℚ × ℚ :=
  let integer := ⌊q⌋₊
  let small := ordinaryRationalExp (q - integer) 1 16
  ((2.71828182 : ℚ)^integer * small.1, (2.71828184 : ℚ)^integer * small.2)

private theorem centralLateAPExpOne : (2.71828182 : ℝ) ≤ exp 1 ∧ exp 1 ≤ 2.71828184 := by
  have enclosure := ordinaryRationalExp_sound (argument := 1) (scale := 1) (terms := 16)
    (by norm_num) (by norm_num) (by decide) (by decide)
  have lower : (2.71828182 : ℚ) ≤ (ordinaryRationalExp 1 1 16).1 := by decide +kernel
  have upper : (ordinaryRationalExp 1 1 16).2 ≤ (2.71828184 : ℚ) := by decide +kernel
  have first := (Rat.cast_le (K := ℝ)).mpr lower
  have last := (Rat.cast_le (K := ℝ)).mpr upper
  norm_num at first last enclosure ⊢
  exact ⟨first.trans enclosure.1, enclosure.2.trans last⟩

private theorem centralLateAPExpPositive_sound {q : ℚ} (nonnegative : 0 ≤ q) :
    let bounds := centralLateAPExpPositive q
    0 < bounds.1 ∧ (bounds.1 : ℝ) ≤ exp (q : ℝ) ∧ exp (q : ℝ) ≤ (bounds.2 : ℝ) := by
  let integer := ⌊q⌋₊
  let fraction := q - (integer : ℚ)
  have fractionNN : 0 ≤ fraction := sub_nonneg.mpr (Nat.floor_le nonnegative)
  have fractionSmall : fraction ≤ 1 := by
    have bound := Nat.lt_floor_add_one q
    unfold fraction integer
    linarith only [bound]
  have small := ordinaryRationalExp_sound fractionNN (scale := 1) (terms := 16)
    (by simpa only [Nat.cast_one] using fractionSmall) (by decide) (by decide)
  have lowerPositive : 0 < (ordinaryRationalExp fraction 1 16).1 := by
    unfold ordinaryRationalExp
    simp only [Nat.cast_one, div_one, pow_one]
    have terms (k : ℕ) (_ : k ∈ range 16) : 0 ≤ fraction ^ k / (k.factorial : ℚ) :=
      div_nonneg (pow_nonneg fractionNN _) (by positivity)
    have one : (1 : ℚ) ≤ ∑ k ∈ range 16, fraction ^ k / (k.factorial : ℚ) := by
      simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] using
        (single_le_sum terms (by decide : 0 ∈ range 16))
    exact zero_lt_one.trans_le one
  have positiveReal : 0 < ((ordinaryRationalExp fraction 1 16).1 : ℝ) :=
    (Rat.cast_pos (K := ℝ)).mpr lowerPositive
  have split : exp (q : ℝ) = (exp (1 : ℝ))^integer * exp (fraction : ℝ) := by
    have ratio : (q : ℝ) = (integer : ℝ) * 1 + (fraction : ℝ) := by
      unfold fraction
      push_cast
      ring
    rw [ratio, exp_add, exp_nat_mul]
  refine ⟨mul_pos (pow_pos (by norm_num) _) lowerPositive, ?_, ?_⟩
  · change (((2.71828182 : ℚ)^integer * (ordinaryRationalExp fraction 1 16).1 : ℚ) : ℝ) ≤ exp (q : ℝ)
    rw [split]
    push_cast
    norm_num
    have first := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71828182) centralLateAPExpOne.1 integer
    norm_num at first
    exact mul_le_mul first small.1 positiveReal.le (exp_pos (integer : ℝ)).le
  · change exp (q : ℝ) ≤ (((2.71828184 : ℚ)^integer * (ordinaryRationalExp fraction 1 16).2 : ℚ) : ℝ)
    rw [split]
    push_cast
    norm_num
    have last := pow_le_pow_left₀ (exp_pos _).le centralLateAPExpOne.2 integer
    norm_num at last
    exact mul_le_mul last small.2 (exp_pos _).le (pow_nonneg (by norm_num) _)

private def centralLateAPExpRational (q : ℚ) : ℚ × ℚ :=
  if q < 0 then
    let bounds := centralLateAPExpPositive (-q)
    (1 / bounds.2, 1 / bounds.1)
  else centralLateAPExpPositive q

private theorem centralLateAPExpRational_sound (q : ℚ) :
    ((centralLateAPExpRational q).1 : ℝ) ≤ exp (q : ℝ) ∧ exp (q : ℝ) ≤ ((centralLateAPExpRational q).2 : ℝ) := by
  unfold centralLateAPExpRational
  split_ifs with negative
  · obtain ⟨positive, below, above⟩ := centralLateAPExpPositive_sound (neg_nonneg.mpr negative.le)
    push_cast at below above ⊢
    rw [exp_neg] at below above
    have expLower := (Rat.cast_pos (K := ℝ)).mpr positive
    constructor
    · simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr (exp_pos _)) above
    · simpa only [one_div, inv_inv] using one_div_le_one_div_of_le expLower below
  · exact (centralLateAPExpPositive_sound (le_of_not_gt negative)).2

/-- Signed exponential enclosure with an integer part and a Taylor enclosure
only on the fractional part. This keeps the certificate denominators small. -/
def centralLateAPExp {x : ℝ} (input : Bound x) : Bound (exp x) :=
  (⟨(centralLateAPExpRational input.lo).1, (centralLateAPExpRational input.hi).2,
    input.valid, fun checked => by
      have bounds := input.sound checked
      exact ⟨(centralLateAPExpRational_sound input.lo).1.trans (exp_le_exp.mpr bounds.1),
        (exp_le_exp.mpr bounds.2).trans (centralLateAPExpRational_sound input.hi).2⟩⟩ : Bound (exp x)).round

def centralLateAPPow {x : ℝ} (input : Bound x) (degree : ℕ) : Bound (x^degree) :=
  (⟨input.lo^degree, input.hi^degree, input.valid && decide (0 ≤ input.lo), fun checked => by
    obtain ⟨old, nonnegative⟩ := Bool.and_eq_true_iff.mp checked
    have bounds := input.sound old
    have lower := (Rat.cast_nonneg (K := ℝ)).mpr (of_decide_eq_true nonnegative)
    push_cast
    exact ⟨pow_le_pow_left₀ lower bounds.1 degree,
      pow_le_pow_left₀ (lower.trans bounds.1) bounds.2 degree⟩⟩ : Bound (x^degree)).round

private def centralLateAPLogRatio (numerator denominator : ℕ) : Bound (log ((numerator : ℝ) / denominator)) :=
  let scale := (numerator / denominator).log2
  let ln2 := ordinaryRationalLogStep 2 1 12
  let reduced := ordinaryRationalLogStep numerator (denominator * 2^scale) 12
  (⟨(scale : ℚ) * ln2.1 + reduced.1, (scale : ℚ) * ln2.2 + reduced.2,
    decide (0 < denominator ∧ denominator * 2^scale ≤ numerator), fun checked => by
      obtain ⟨positive, ordered⟩ := of_decide_eq_true checked
      have scaledPositive : 0 < denominator * 2^scale := by positivity
      have positiveReal : (0 : ℝ) < numerator := Nat.cast_pos.mpr (scaledPositive.trans_le ordered)
      have denomPositive : (0 : ℝ) < denominator := Nat.cast_pos.mpr positive
      have identity : log ((numerator : ℝ) / denominator) = (scale : ℝ) * log 2 +
          log ((numerator : ℝ) / ((denominator : ℝ) * 2^scale)) := by
        rw [log_div positiveReal.ne' denomPositive.ne',
          log_div positiveReal.ne' (by positivity), log_mul denomPositive.ne' (by positivity), log_pow]
        ring
      obtain ⟨lower, upper⟩ := ordinaryRationalLogStep_sound scaledPositive ordered 12
      obtain ⟨a, b⟩ := ordinaryRationalLogStep_sound (by decide : 0 < 1) (by decide : (1 : ℕ) ≤ 2) 12
      norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at a b
      push_cast at lower upper ⊢
      rw [identity]
      exact ⟨add_le_add (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)) lower,
        add_le_add (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)) upper⟩⟩ :
    Bound (log ((numerator : ℝ) / denominator))).round

def centralLateAPLog251 : Bound (log (251 : ℝ)) :=
  (centralLateAPLogRatio 251 1).transport (by norm_num)

def centralLateAPLogLength (left right : ℕ) {length : ℝ} (leftPositive : 0 < left)
    (first : (left : ℝ) ≤ length) (last : length ≤ (right : ℝ)) : Bound (log ((3 / 32 : ℝ) * length)) :=
  let lower := centralLateAPLogRatio (3 * left) 32
  let upper := centralLateAPLogRatio (3 * right) 32
  ⟨lower.lo, upper.hi, lower.valid && upper.valid, fun checked => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp checked
    have leftRealPositive : (0 : ℝ) < left := Nat.cast_pos.mpr leftPositive
    have lengthPositive := leftRealPositive.trans_le first
    have lowerCompare := log_le_log (show 0 < (3 / 32 : ℝ) * (left : ℝ) by positivity)
      (mul_le_mul_of_nonneg_left first (by norm_num : (0 : ℝ) ≤ 3 / 32))
    have upperCompare := log_le_log (show 0 < (3 / 32 : ℝ) * length by positivity)
      (mul_le_mul_of_nonneg_left last (by norm_num : (0 : ℝ) ≤ 3 / 32))
    have l := (lower.sound a).1
    have u := (upper.sound b).2
    push_cast at l u
    norm_num at l u
    have leftEq : (3 * (left : ℝ)) / 32 = (3 / 32) * (left : ℝ) := by ring
    have rightEq : (3 * (right : ℝ)) / 32 = (3 / 32) * (right : ℝ) := by ring
    rw [leftEq] at l
    rw [rightEq] at u
    exact ⟨l.trans lowerCompare, upperCompare.trans u⟩⟩

#print axioms centralLateAPExp
#print axioms centralLateAPLogLength

end

end UnifiedSievePilot
