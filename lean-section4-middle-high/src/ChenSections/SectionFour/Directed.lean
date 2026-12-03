import ChenSections.LowerRowProofInterval
import Mathlib.Analysis.Real.Sqrt

namespace ChenSections.SectionFour

open Finset Real LowerRowProof

noncomputable section

namespace Directed

/-- Round to an absolute decimal grid, preserving both outward inequalities. -/
def roundAt {x : ℝ} (a : Bound x) (digits : ℕ) : Bound x where
  lo := ⌊a.lo * (10^digits : ℚ)⌋ / (10^digits : ℚ)
  hi := ⌈a.hi * (10^digits : ℚ)⌉ / (10^digits : ℚ)
  valid := a.valid
  sound h := by
    have hlo : (⌊a.lo * (10^digits : ℚ)⌋ : ℚ) / (10^digits : ℚ) ≤ a.lo :=
      (div_le_iff₀ (by positivity)).2 (Int.floor_le _)
    have hhi : a.hi ≤ (⌈a.hi * (10^digits : ℚ)⌉ : ℚ) / (10^digits : ℚ) :=
      (le_div_iff₀ (by positivity)).2 (Int.le_ceil _)
    exact ⟨(Rat.cast_le.mpr hlo).trans (a.sound h).1, (a.sound h).2.trans (Rat.cast_le.mpr hhi)⟩

def minBound {x y : ℝ} (a : Bound x) (b : Bound y) : Bound (min x y) where
  lo := min a.lo b.lo
  hi := min a.hi b.hi
  valid := a.valid && b.valid
  sound h := by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    push_cast
    exact ⟨min_le_min (a.sound ha).1 (b.sound hb).1, min_le_min (a.sound ha).2 (b.sound hb).2⟩

def maxBound {x y : ℝ} (a : Bound x) (b : Bound y) : Bound (max x y) where
  lo := max a.lo b.lo
  hi := max a.hi b.hi
  valid := a.valid && b.valid
  sound h := by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    push_cast
    exact ⟨max_le_max (a.sound ha).1 (b.sound hb).1, max_le_max (a.sound ha).2 (b.sound hb).2⟩

/-- A proposed square-root enclosure is accepted only by exact squared comparisons. -/
def sqrtWitness (q lo hi : ℚ) : Bound (sqrt (q : ℝ)) where
  lo := lo
  hi := hi
  valid := decide (0 ≤ lo ∧ lo^2 ≤ q ∧ 0 ≤ hi ∧ q ≤ hi^2)
  sound h := by
    obtain ⟨hlo, hloSq, hhi, hhiSq⟩ := of_decide_eq_true h
    have hloReal : 0 ≤ (lo : ℝ) := by exact_mod_cast hlo
    have hhiReal : 0 ≤ (hi : ℝ) := by exact_mod_cast hhi
    have hloSqReal : (lo : ℝ)^2 ≤ (q : ℝ) := by exact_mod_cast hloSq
    have hhiSqReal : (q : ℝ) ≤ (hi : ℝ)^2 := by exact_mod_cast hhiSq
    have hqReal : 0 ≤ (q : ℝ) := (sq_nonneg (lo : ℝ)).trans hloSqReal
    exact ⟨(Real.le_sqrt hloReal hqReal).2 hloSqReal,
      Real.sqrt_le_iff.2 ⟨hhiReal, hhiSqReal⟩⟩

def sqrtAt (q : ℚ) (digits : ℕ := 28) : Bound (sqrt (q : ℝ)) :=
  let scale : ℚ := 10^digits
  let root := Nat.sqrt ⌊q * scale^2⌋₊
  sqrtWitness q ((root : ℚ) / scale) (((root : ℚ) + 1) / scale)

def sqrtBound {x : ℝ} (a : Bound x) (digits : ℕ := 28) : Bound (sqrt x) :=
  let lower := sqrtAt (max 0 a.lo) digits
  let upper := sqrtAt (max 0 a.hi) digits
  { lo := lower.lo
    hi := upper.hi
    valid := a.valid && (lower.valid && upper.valid)
    sound h := by
      obtain ⟨ha, hr⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hl, hu⟩ := Bool.and_eq_true_iff.mp hr
      have hlo : sqrt (max 0 (a.lo : ℝ)) ≤ sqrt x := by
        by_cases hx : 0 ≤ x
        · exact Real.sqrt_le_sqrt (max_le hx (a.sound ha).1)
        · have hzero : max 0 (a.lo : ℝ) = 0 := max_eq_left ((a.sound ha).1.trans (le_of_not_ge hx))
          rw [hzero, Real.sqrt_zero]
          exact Real.sqrt_nonneg _
      have hhi : sqrt x ≤ sqrt (max 0 (a.hi : ℝ)) :=
        Real.sqrt_le_sqrt ((a.sound ha).2.trans (le_max_right _ _))
      have hloCast : sqrt ((max 0 a.lo : ℚ) : ℝ) ≤ sqrt x := by simpa using hlo
      have hhiCast : sqrt x ≤ sqrt ((max 0 a.hi : ℚ) : ℝ) := by simpa using hhi
      exact ⟨(lower.sound hl).1.trans hloCast, hhiCast.trans (upper.sound hu).2⟩ }

/-- Exponentiate with directed rounding after each binary powering step. -/
def powAt {x : ℝ} (a : Bound x) (digits n : ℕ) : Bound (x^n) :=
  if hn : n = 0 then
    (Bound.exact 1).transport (by simp [hn])
  else
    let half := powAt a digits (n / 2)
    let square := roundAt (half.mul half) digits
    if he : n % 2 = 0 then
      square.transport (by rw [← pow_add]; congr 1; omega)
    else
      (roundAt (square.mul a) digits).transport (by rw [← pow_add, ← pow_succ]; congr 1; omega)
termination_by n
decreasing_by omega

/-- Taylor evaluation on the unit interval with a proved enclosure for the tail. -/
def expUnit (q : ℚ) (terms : ℕ := 38) : Bound (exp (q : ℝ)) where
  lo := ∑ m ∈ range terms, q^m / (m.factorial : ℚ)
  hi := (∑ m ∈ range terms, q^m / (m.factorial : ℚ)) +
    q^terms * ((terms : ℚ) + 1) / ((terms.factorial : ℚ) * (terms : ℚ))
  valid := decide (0 ≤ q ∧ q ≤ 1 ∧ 0 < terms)
  sound h := by
    obtain ⟨hlo, hhi, hterms⟩ := of_decide_eq_true h
    have hloReal : 0 ≤ (q : ℝ) := by exact_mod_cast hlo
    have hhiReal : (q : ℝ) ≤ 1 := by exact_mod_cast hhi
    push_cast
    exact ⟨Real.sum_le_exp_of_nonneg hloReal terms, Real.exp_bound' hloReal hhiReal hterms⟩

private def expNonnegative (q : ℚ) : Bound (exp (q : ℝ)) :=
  let integer := ⌊q⌋₊
  let fraction := q - (integer : ℚ)
  let integralPart : Bound (exp (integer : ℝ)) :=
    (powAt (roundAt (expUnit 1) 42) 42 integer).transport (by
      simpa using (Real.exp_nat_mul (1 : ℝ) integer).symm)
  roundAt ((integralPart.mul (expUnit fraction)).transport (by
    rw [← Real.exp_add]
    congr 1
    dsimp [fraction]
    push_cast
    ring)) 42

/-- Keep relative precision when a negative exponential becomes very small.
Round only after applying its coefficient when using an absolute target grid. -/
def expRational (q : ℚ) : Bound (exp (q : ℝ)) :=
  if q < 0 then
    (expNonnegative (-q)).invPos.transport (by
      rw [Rat.cast_neg, Real.exp_neg, one_div, inv_inv])
  else expNonnegative q

def expTimes (factor exponent : ℚ) (digits : ℕ := 28) :
    Bound ((factor : ℝ) * exp (exponent : ℝ)) :=
  roundAt ((Bound.exact factor).mul (expRational exponent)) digits

/-- Prove a floor value from a checked interval with a strict upper edge. -/
def floorMatches {x : ℝ} (a : Bound x) (candidate : ℤ) : Bool :=
  a.valid && decide ((candidate : ℚ) ≤ a.lo ∧ a.hi < (candidate : ℚ) + 1)

theorem floor_eq_of_matches {x : ℝ} {a : Bound x} {candidate : ℤ}
    (h : floorMatches a candidate = true) : ⌊x⌋ = candidate := by
  obtain ⟨ha, hh⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hlo, hhi⟩ := of_decide_eq_true hh
  have hloReal : (candidate : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast hlo
  have hhiReal : (a.hi : ℝ) < (candidate : ℝ) + 1 := by exact_mod_cast hhi
  exact Int.floor_eq_iff.mpr ⟨hloReal.trans (a.sound ha).1, (a.sound ha).2.trans_lt hhiReal⟩

/-- Atanh expansion for the logarithm after reduction to a ratio near one. -/
def logRatio (q : ℚ) (terms : ℕ := 36) : Bound (log ((1 + (q : ℝ)) / (1 - q))) :=
  let series := 2 * ∑ i ∈ range terms, q^(2*i+1) / (2*i+1 : ℕ)
  let error := 2 * q^(2*terms+1) / (1-q^2)
  { lo := series
    hi := series + error
    valid := decide (0 ≤ q ∧ q < 1)
    sound h := by
      obtain ⟨hlo, hhi⟩ := of_decide_eq_true h
      have hloReal : 0 ≤ (q : ℝ) := by exact_mod_cast hlo
      have hhiReal : (q : ℝ) < 1 := by exact_mod_cast hhi
      have hl := Real.sum_range_le_log_div hloReal hhiReal terms
      have hu := Real.log_div_le_sum_range_add hloReal hhiReal terms
      dsimp [series, error]
      push_cast
      constructor
      · linarith only [hl]
      · rw [mul_div_assoc]
        linarith only [hu] }

private def logTwo : Bound (log 2) :=
  roundAt ((logRatio (1/3)).transport (by congr 1; norm_num)) 31

private def logAtLeastOne (q : ℚ) : Bound (log (q : ℝ)) :=
  let power := Nat.log2 ⌊q⌋₊
  let reduced : ℚ := q / (2^power)
  let argument := (reduced - 1) / (reduced + 1)
  let base : Bound ((power : ℝ) * log 2) :=
    ((Bound.exact (power : ℚ)).mul logTwo).transport (by push_cast <;> rfl)
  let remainder := logRatio argument
  let total := base.add remainder
  { lo := total.lo
    hi := total.hi
    valid := total.valid && decide
      (0 < reduced ∧ (1+argument)/(1-argument) = reduced ∧ q = 2^power * reduced)
    sound h := by
      obtain ⟨ht, hc⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hr, ha, hv⟩ := of_decide_eq_true hc
      have hrReal : (0 : ℝ) < reduced := by exact_mod_cast hr
      have haReal : (1+(argument : ℝ))/(1-argument) = (reduced : ℝ) := by exact_mod_cast ha
      have hvReal : (q : ℝ) = (2:ℝ)^power * (reduced : ℝ) := by exact_mod_cast hv
      have identity :
          log (q : ℝ) = (power : ℝ) * log 2 + log ((1+(argument : ℝ))/(1-argument)) := by
        rw [haReal, hvReal, Real.log_mul (by positivity) hrReal.ne', Real.log_pow]
      rw [identity]
      exact total.sound ht }

def logRational (q : ℚ) : Bound (log (q : ℝ)) :=
  if q < 1 then
    (logAtLeastOne q⁻¹).neg.transport (by rw [Rat.cast_inv, Real.log_inv, neg_neg])
  else logAtLeastOne q

def logBound {x : ℝ} (a : Bound x) : Bound (log x) :=
  let lower := logRational a.lo
  let upper := logRational a.hi
  { lo := lower.lo
    hi := upper.hi
    valid := a.valid && (lower.valid && (upper.valid && decide (0 < a.lo)))
    sound h := by
      obtain ⟨ha, hr⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hr
      obtain ⟨hu, hp⟩ := Bool.and_eq_true_iff.mp hr
      have hpos : (0 : ℝ) < a.lo := Rat.cast_pos.mpr (of_decide_eq_true hp)
      have hx := a.sound ha
      exact ⟨(lower.sound hl).1.trans (Real.log_le_log hpos hx.1),
        (Real.log_le_log (hpos.trans_le hx.1) hx.2).trans (upper.sound hu).2⟩ }

end Directed
end
end ChenSections.SectionFour
