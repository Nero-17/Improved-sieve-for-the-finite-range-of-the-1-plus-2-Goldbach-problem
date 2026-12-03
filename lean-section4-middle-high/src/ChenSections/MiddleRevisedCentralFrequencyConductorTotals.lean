import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace ChenSections.MiddleRevised

open Finset Real
open scoped BigOperators

noncomputable section

/-- The common width for the two unmatched Selberg factors. -/
def commonFrequencyGroupWidth (R : ℝ) (r j : ℕ) : ℝ := R / ((r : ℝ) * j)

def commonFrequencyConductorA (R harmonic : ℝ) : ℝ :=
  0.237 * 1.032 * exp (1 / 198) + 1100 * exp (1 / 18) * harmonic ^ 2 / R

def commonFrequencyConductorB (R harmonic : ℝ) : ℝ :=
  0.237 * commonFrequencyConductorA R harmonic + 1100 * exp (1 / 9) * harmonic ^ 2 / R

/-- The length term before charging the two independent head averages. -/
def commonFrequencyConductorLength (R harmonic shortTop beta logWidth minimum : ℝ) : ℝ :=
  exp (1 / 6) * harmonic ^ 3 * (shortTop * beta / (2 * R ^ 2)) *
    (0.237 * logWidth + 1100 * harmonic / minimum)

private theorem commonFrequency_width_moment (rows columns : Finset ℕ) (h : ℕ → ℝ) (R : ℝ) (power : ℕ) :
    (∑ r ∈ rows, h r * ∑ j ∈ columns, commonFrequencyGroupWidth R r j ^ power) =
      R ^ power * (∑ r ∈ rows, h r / (r : ℝ) ^ power) * (∑ j ∈ columns, 1 / (j : ℝ) ^ power) := by
  have row (r : ℕ) : (∑ j ∈ columns, commonFrequencyGroupWidth R r j ^ power) =
      (R ^ power / (r : ℝ) ^ power) * (∑ j ∈ columns, 1 / (j : ℝ) ^ power) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [commonFrequencyGroupWidth, mul_pow, div_eq_mul_inv, mul_inv_rev, one_mul]
    ring
  simp_rw [row]
  calc
    _ = (∑ r ∈ rows, h r * (R ^ power / (r : ℝ) ^ power)) * (∑ j ∈ columns, 1 / (j : ℝ) ^ power) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- The two independent width moments used by the positive conductor sums. -/
theorem commonFrequency_width_totals (rows columns : Finset ℕ) (h : ℕ → ℝ) {R harmonic : ℝ}
    (RPos : 0 < R) (harmonicNonneg : 0 ≤ harmonic)
    (rowFirst : (∑ r ∈ rows, h r / (r : ℝ)) ≤ exp (1 / 18))
    (columnFirst : (∑ j ∈ columns, 1 / (j : ℝ)) ≤ harmonic)
    (rowSecond : (∑ r ∈ rows, h r / (r : ℝ) ^ 2) ≤ exp (1 / 198))
    (columnSecond : (∑ j ∈ columns, 1 / (j : ℝ) ^ 2) ≤ 1.032) :
    (∑ r ∈ rows, h r * ∑ j ∈ columns, commonFrequencyGroupWidth R r j *
        (0.237 * commonFrequencyGroupWidth R r j + 1100 * harmonic)) ≤ R ^ 2 * commonFrequencyConductorA R harmonic ∧
    (∑ r ∈ rows, h r * ∑ j ∈ columns, commonFrequencyGroupWidth R r j) ≤
      R * (exp (1 / 9) * harmonic) := by
  let width := commonFrequencyGroupWidth R
  have firstEq : (∑ r ∈ rows, h r * ∑ j ∈ columns, width r j) =
      R * (∑ r ∈ rows, h r / (r : ℝ)) * (∑ j ∈ columns, 1 / (j : ℝ)) := by
    simpa only [width, pow_one] using commonFrequency_width_moment rows columns h R 1
  have first : (∑ r ∈ rows, h r * ∑ j ∈ columns, width r j) ≤ R * exp (1 / 18) * harmonic := by
    rw [firstEq]
    apply mul_le_mul (mul_le_mul_of_nonneg_left rowFirst RPos.le) columnFirst
    · exact Finset.sum_nonneg (fun _ _ => by positivity)
    · positivity
  have second : (∑ r ∈ rows, h r * ∑ j ∈ columns, width r j ^ 2) ≤
      R ^ 2 * exp (1 / 198) * 1.032 := by
    rw [show width = commonFrequencyGroupWidth R from rfl, commonFrequency_width_moment]
    apply mul_le_mul (mul_le_mul_of_nonneg_left rowSecond (sq_nonneg _)) columnSecond
    · exact Finset.sum_nonneg (fun _ _ => by positivity)
    · positivity
  constructor
  · change (∑ r ∈ rows, h r * ∑ j ∈ columns, width r j * (0.237 * width r j + 1100 * harmonic)) ≤ _
    calc
      _ = 0.237 * (∑ r ∈ rows, h r * ∑ j ∈ columns, width r j ^ 2) +
          (1100 * harmonic) * (∑ r ∈ rows, h r * ∑ j ∈ columns, width r j) := by
        rw [Finset.mul_sum (s := rows) (a := 0.237), Finset.mul_sum (s := rows) (a := 1100 * harmonic),
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r _
        simp only [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ 0.237 * (R ^ 2 * exp (1 / 198) * 1.032) + (1100 * harmonic) * (R * exp (1 / 18) * harmonic) :=
        add_le_add (mul_le_mul_of_nonneg_left second (by norm_num))
          (mul_le_mul_of_nonneg_left first (by positivity))
      _ = _ := by unfold commonFrequencyConductorA; field_simp [RPos.ne']
  · refine first.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by norm_num)) harmonicNonneg) RPos.le

/-- Turn a weighted interval count into the sharper linear bound on active groups. -/
theorem commonFrequency_active_v_mass_le {R harmonic W minimum : ℝ} (vSet : Finset ℕ) (c : ℕ → ℝ)
    {r j : ℕ} (RNonneg : 0 ≤ R) (minimumPos : 0 < minimum)
    (intervalBound : W * (∑ v ∈ vSet, c v) ≤ 0.237 * commonFrequencyGroupWidth R r j + 1100 * harmonic)
    (wide : vSet.Nonempty → minimum ≤ commonFrequencyGroupWidth R r j)
    (errorRatio : 0.237 + 1100 * harmonic / minimum ≤ 1) :
    W * (∑ v ∈ vSet, c v) ≤ commonFrequencyGroupWidth R r j := by
  rcases vSet.eq_empty_or_nonempty with empty | active
  · simp only [empty, Finset.sum_empty, mul_zero]
    exact div_nonneg RNonneg (by positivity : 0 ≤ (r : ℝ) * j)
  · refine intervalBound.trans ?_
    have error : 1100 * harmonic ≤ (1 - 0.237) * minimum := by
      apply (div_le_iff₀ minimumPos).mp
      linarith only [errorRatio]
    calc
      _ ≤ 0.237 * commonFrequencyGroupWidth R r j + (1 - 0.237) * commonFrequencyGroupWidth R r j := by
        exact add_le_add le_rfl (error.trans (mul_le_mul_of_nonneg_left (wide active) (by norm_num)))
      _ = _ := by ring

/-- The long sum and the constant part of the short sum for a fixed head modulus. -/
theorem commonFrequency_conductor_constant_totals
    (rows columns : Finset ℕ) (vSet : ℕ → ℕ → Finset ℕ) (uSet : ℕ → ℕ → ℕ → Finset ℕ)
    (h c : ℕ → ℝ) {R harmonic W : ℝ} (RPos : 0 < R) (harmonicNonneg : 0 ≤ harmonic) (WPos : 0 < W)
    (hNonneg : ∀ r ∈ rows, 0 ≤ h r) (cNonneg : ∀ n, 0 ≤ c n)
    (largeWidth : (∑ r ∈ rows, h r * ∑ j ∈ columns, commonFrequencyGroupWidth R r j *
        (0.237 * commonFrequencyGroupWidth R r j + 1100 * harmonic)) ≤ R ^ 2 * commonFrequencyConductorA R harmonic)
    (smallWidth : (∑ r ∈ rows, h r * ∑ j ∈ columns, commonFrequencyGroupWidth R r j) ≤
      R * (exp (1 / 9) * harmonic))
    (vInterval : ∀ r ∈ rows, ∀ j ∈ columns, W * (∑ v ∈ vSet r j, c v) ≤
      0.237 * commonFrequencyGroupWidth R r j + 1100 * harmonic)
    (vLinear : ∀ r ∈ rows, ∀ j ∈ columns, W * (∑ v ∈ vSet r j, c v) ≤ commonFrequencyGroupWidth R r j)
    (uInterval : ∀ r ∈ rows, ∀ j ∈ columns, ∀ v ∈ vSet r j,
      W * (∑ u ∈ uSet r j v, c u) ≤ 0.237 * commonFrequencyGroupWidth R r j + 1100 * harmonic) :
    (∑ r ∈ rows, h r * ∑ j ∈ columns, ∑ v ∈ vSet r j, c v * commonFrequencyGroupWidth R r j) ≤
      (R ^ 2 / W) * commonFrequencyConductorA R harmonic ∧
    (∑ r ∈ rows, h r * ∑ j ∈ columns, ∑ v ∈ vSet r j, c v * ∑ u ∈ uSet r j v, c u) ≤
      (R ^ 2 / W ^ 2) * commonFrequencyConductorB R harmonic := by
  let width := commonFrequencyGroupWidth R
  let count (r j : ℕ) := 0.237 * width r j + 1100 * harmonic
  have widthNonneg (r j : ℕ) : 0 ≤ width r j := div_nonneg RPos.le (by positivity)
  have vBound (r : ℕ) (rMem : r ∈ rows) (j : ℕ) (jMem : j ∈ columns) :
      (∑ v ∈ vSet r j, c v) ≤ count r j / W := by
    apply (le_div_iff₀ WPos).mpr
    rw [mul_comm]
    exact vInterval r rMem j jMem
  have oneLinear (r : ℕ) (rMem : r ∈ rows) (j : ℕ) (jMem : j ∈ columns) :
      (∑ v ∈ vSet r j, c v) ≤ width r j / W := by
    apply (le_div_iff₀ WPos).mpr
    rw [mul_comm]
    exact vLinear r rMem j jMem
  constructor
  · calc
      _ ≤ ∑ r ∈ rows, h r * ∑ j ∈ columns, (width r j * count r j) / W := by
        apply Finset.sum_le_sum
        intro r rMem
        apply mul_le_mul_of_nonneg_left _ (hNonneg r rMem)
        apply Finset.sum_le_sum
        intro j jMem
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right (vBound r rMem j jMem) (widthNonneg r j)).trans_eq (by ring)
      _ = (∑ r ∈ rows, h r * ∑ j ∈ columns, width r j * count r j) / W := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun r _ => by rw [← Finset.sum_div, mul_div_assoc])
      _ ≤ (R ^ 2 * commonFrequencyConductorA R harmonic) / W := div_le_div_of_nonneg_right largeWidth WPos.le
      _ = _ := by ring
  · have block (r : ℕ) (rMem : r ∈ rows) (j : ℕ) (jMem : j ∈ columns) :
        (∑ v ∈ vSet r j, c v * ∑ u ∈ uSet r j v, c u) ≤
          (0.237 * (width r j * count r j) + 1100 * harmonic * width r j) / W ^ 2 := by
      have inner (v : ℕ) (vMem : v ∈ vSet r j) : (∑ u ∈ uSet r j v, c u) ≤ count r j / W := by
        apply (le_div_iff₀ WPos).mpr
        rw [mul_comm]
        exact uInterval r rMem j jMem v vMem
      calc
        _ ≤ ∑ v ∈ vSet r j, c v * (count r j / W) :=
          Finset.sum_le_sum (fun v vMem => mul_le_mul_of_nonneg_left (inner v vMem) (cNonneg v))
        _ = (0.237 * width r j / W) * (∑ v ∈ vSet r j, c v) +
            (1100 * harmonic / W) * (∑ v ∈ vSet r j, c v) := by
          rw [← Finset.sum_mul]
          unfold count
          ring
        _ ≤ (0.237 * width r j / W) * (count r j / W) +
            (1100 * harmonic / W) * (width r j / W) := by
          exact add_le_add (mul_le_mul_of_nonneg_left (vBound r rMem j jMem)
            (div_nonneg (mul_nonneg (by norm_num) (widthNonneg r j)) WPos.le))
            (mul_le_mul_of_nonneg_left (oneLinear r rMem j jMem) (by positivity))
        _ = _ := by ring
    calc
      _ ≤ ∑ r ∈ rows, h r * ∑ j ∈ columns,
          (0.237 * (width r j * count r j) + 1100 * harmonic * width r j) / W ^ 2 :=
        Finset.sum_le_sum (fun r rMem => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun j jMem => block r rMem j jMem)) (hNonneg r rMem))
      _ = (0.237 * (∑ r ∈ rows, h r * ∑ j ∈ columns, width r j * count r j) +
          (1100 * harmonic) * (∑ r ∈ rows, h r * ∑ j ∈ columns, width r j)) / W ^ 2 := by
        rw [Finset.mul_sum (s := rows) (a := 0.237), Finset.mul_sum (s := rows) (a := 1100 * harmonic),
          ← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro r _
        rw [← Finset.sum_div, ← mul_div_assoc]
        congr 1
        simp only [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ (0.237 * (R ^ 2 * commonFrequencyConductorA R harmonic) +
          (1100 * harmonic) * (R * (exp (1 / 9) * harmonic))) / W ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact add_le_add (mul_le_mul_of_nonneg_left largeWidth (by norm_num))
          (mul_le_mul_of_nonneg_left smallWidth (by positivity))
      _ = _ := by unfold commonFrequencyConductorB; field_simp [RPos.ne', WPos.ne']

/-- The reciprocal part of the fixed-head short sum supplies both factors of `1/W`. -/
theorem commonFrequency_conductor_length_total
    (rows columns : Finset ℕ) (vSet : ℕ → ℕ → Finset ℕ) (uSet : ℕ → ℕ → ℕ → Finset ℕ)
    (h c : ℕ → ℝ) (head : ℕ) {R harmonic W shortTop beta logWidth minimum : ℝ}
    (RPos : 0 < R) (WPos : 0 < W) (headPos : 0 < head) (harmonicNonneg : 0 ≤ harmonic)
    (shortTopNonneg : 0 ≤ shortTop) (betaNonneg : 0 ≤ beta) (logWidthNonneg : 0 ≤ logWidth) (minimumPos : 0 < minimum)
    (hNonneg : ∀ r ∈ rows, 0 ≤ h r) (cNonneg : ∀ n, 0 ≤ c n)
    (uReciprocal : ∀ r ∈ rows, ∀ j ∈ columns, ∀ v ∈ vSet r j,
      W * (∑ u ∈ uSet r j v, c u / (u : ℝ)) ≤ 0.237 * logWidth + 1100 * harmonic / minimum)
    (outerHarmonic : W * (∑ r ∈ rows, h r * ∑ j ∈ columns, ∑ v ∈ vSet r j, c v / ((j : ℝ) * v)) ≤
      exp (1 / 6) * harmonic ^ 3) :
    (∑ r ∈ rows, h r * ∑ j ∈ columns, ∑ v ∈ vSet r j, c v * ∑ u ∈ uSet r j v,
        c u * (shortTop * beta / (2 * ((head : ℝ) * j * v * u)))) ≤
      (R ^ 2 / W ^ 2) * commonFrequencyConductorLength R harmonic shortTop beta logWidth minimum / (head : ℝ) := by
  let reciprocal := 0.237 * logWidth + 1100 * harmonic / minimum
  let lengthScale := (shortTop * beta / 2) * (reciprocal / W) / (head : ℝ)
  have headRealPos : (0 : ℝ) < head := Nat.cast_pos.mpr headPos
  have reciprocalNonneg : 0 ≤ reciprocal := by dsimp [reciprocal]; positivity
  have lengthScaleNonneg : 0 ≤ lengthScale := by dsimp [lengthScale]; positivity
  have block (r : ℕ) (rMem : r ∈ rows) (j : ℕ) (jMem : j ∈ columns) (v : ℕ) (vMem : v ∈ vSet r j) :
      c v * (∑ u ∈ uSet r j v, c u * (shortTop * beta / (2 * ((head : ℝ) * j * v * u)))) ≤
        (c v / ((j : ℝ) * v)) * lengthScale := by
    have inner : (∑ u ∈ uSet r j v, c u / (u : ℝ)) ≤ reciprocal / W := by
      apply (le_div_iff₀ WPos).mpr
      rw [mul_comm]
      exact uReciprocal r rMem j jMem v vMem
    have distribute : (∑ u ∈ uSet r j v, c u * (shortTop * beta / (2 * ((head : ℝ) * j * v * u)))) =
        (shortTop * beta / (2 * ((head : ℝ) * j * v))) * (∑ u ∈ uSet r j v, c u / (u : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by simp only [div_eq_mul_inv, mul_inv_rev]; ring)
    rw [distribute]
    have coefficientNonneg : 0 ≤ shortTop * beta / (2 * ((head : ℝ) * j * v)) := by positivity
    calc
      _ ≤ c v * ((shortTop * beta / (2 * ((head : ℝ) * j * v))) * (reciprocal / W)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left inner coefficientNonneg) (cNonneg v)
      _ = _ := by unfold lengthScale; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have harmonicBound : (∑ r ∈ rows, h r * ∑ j ∈ columns, ∑ v ∈ vSet r j, c v / ((j : ℝ) * v)) ≤
      exp (1 / 6) * harmonic ^ 3 / W := by
    apply (le_div_iff₀ WPos).mpr
    rw [mul_comm]
    exact outerHarmonic
  calc
    _ ≤ ∑ r ∈ rows, h r * ∑ j ∈ columns, ∑ v ∈ vSet r j, (c v / ((j : ℝ) * v)) * lengthScale :=
      Finset.sum_le_sum (fun r rMem => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun j jMem => Finset.sum_le_sum (fun v vMem => block r rMem j jMem v vMem))) (hNonneg r rMem))
    _ = (∑ r ∈ rows, h r * ∑ j ∈ columns, ∑ v ∈ vSet r j, c v / ((j : ℝ) * v)) * lengthScale := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      rw [mul_assoc (h r), Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => by rw [Finset.sum_mul])
    _ ≤ (exp (1 / 6) * harmonic ^ 3 / W) * lengthScale :=
      mul_le_mul_of_nonneg_right harmonicBound lengthScaleNonneg
    _ = _ := by
      unfold lengthScale reciprocal commonFrequencyConductorLength
      field_simp [RPos.ne', WPos.ne', headRealPos.ne', minimumPos.ne']

/-- Combine the independent long and short head sums with their exact two head moments. -/
theorem commonFrequency_high_head_product {long short R W K A B lengthTerm headMass headReciprocal : ℝ}
    (WPos : 0 < W) (KNonneg : 0 ≤ K) (ANonneg : 0 ≤ A) (BNonneg : 0 ≤ B)
    (lengthNonneg : 0 ≤ lengthTerm) (shortNonneg : 0 ≤ short) (headNonneg : 0 ≤ headMass)
    (headBound : headMass ≤ 1)
    (weightedHeadBound : headMass * headReciprocal ≤ 17 / 225)
    (longBound : long ≤ 2 * K * R ^ 2 * A / W * headMass)
    (shortBound : short ≤ (R ^ 2 / W ^ 2) * (B * headMass + lengthTerm * headReciprocal)) :
    long * short ≤ (2 * K * R ^ 4 * A / W ^ 3) * (B + (17 / 225) * lengthTerm) := by
  have squareBound : headMass ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ headNonneg headBound 2
  have joint : B * headMass ^ 2 + lengthTerm * (headMass * headReciprocal) ≤ B + (17 / 225) * lengthTerm := by
    calc
      _ ≤ B * 1 + lengthTerm * (17 / 225) := add_le_add
        (mul_le_mul_of_nonneg_left squareBound BNonneg)
        (mul_le_mul_of_nonneg_left weightedHeadBound lengthNonneg)
      _ = _ := by ring
  calc
    _ ≤ (2 * K * R ^ 2 * A / W * headMass) *
        ((R ^ 2 / W ^ 2) * (B * headMass + lengthTerm * headReciprocal)) :=
      mul_le_mul longBound shortBound shortNonneg (by positivity)
    _ = (2 * K * R ^ 4 * A / W ^ 3) *
        (B * headMass ^ 2 + lengthTerm * (headMass * headReciprocal)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left joint (by positivity)

#print axioms commonFrequency_width_totals
#print axioms commonFrequency_active_v_mass_le
#print axioms commonFrequency_conductor_constant_totals
#print axioms commonFrequency_conductor_length_total
#print axioms commonFrequency_high_head_product

end

end ChenSections.MiddleRevised
