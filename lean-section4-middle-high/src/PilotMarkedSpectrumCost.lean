import PilotMarkedLogMass
import OrdinaryDirectedExp

namespace UnifiedSievePilot

structure MarkedSpectrumBand where
  cardinality : ℕ
  lastPrime : ℕ
  absoluteTicks : ℕ
  logarithmTicks : ℕ

noncomputable def markedSpectrumCost (volume : ℕ) (length : ℝ)
    (bands : List MarkedSpectrumBand) : ℝ :=
  (75 / 193 : ℝ) / volume * Real.exp (-(length / 2)) *
    (bands.map fun band => (band.cardinality : ℝ) *
      ((band.logarithmTicks : ℝ) / 100000000 + band.absoluteTicks *
        (Real.log 105 / 2 + Real.log (band.lastPrime : ℝ)))).sum

def markedSpectrumRationalBand (band : MarkedSpectrumBand) : ℚ :=
  let head := (ordinaryRationalLog 105 6 20).2
  let last := (ordinaryRationalLog band.lastPrime band.lastPrime.log2 20).2
  (band.cardinality : ℚ) *
    ((band.logarithmTicks : ℚ) / 100000000 + band.absoluteTicks * (head / 2 + last))

def markedSpectrumRationalCost (volume : ℕ) (left : ℚ)
    (bands : List MarkedSpectrumBand) : ℚ :=
  (75 / 193 : ℚ) / volume / (ordinaryRationalExp (left / 2) 64 24).1 *
    (bands.map markedSpectrumRationalBand).sum

private theorem markedSpectrumBand_le_directed (band : MarkedSpectrumBand)
    (lastScale : 2 ^ band.lastPrime.log2 ≤ band.lastPrime) :
    (band.cardinality : ℝ) *
      ((band.logarithmTicks : ℝ) / 100000000 + band.absoluteTicks *
        (Real.log 105 / 2 + Real.log (band.lastPrime : ℝ))) ≤
      (markedSpectrumRationalBand band : ℝ) := by
  have realHead : Real.log (105 : ℝ) ≤ ((ordinaryRationalLog 105 6 20).2 : ℝ) := by
    simpa using (ordinaryRationalLog_sound (by decide : 2 ^ 6 ≤ (105 : ℕ)) 20).2
  have realLast := (ordinaryRationalLog_sound lastScale 20).2
  unfold markedSpectrumRationalBand
  push_cast
  gcongr

/-- Finite logarithm and exponential prices can be checked over the
rationals, using the actual last prime of each integer window. -/
theorem markedSpectrumCost_le_directed {volume : ℕ}
    {left : ℚ} {length : ℝ} (leftNonnegative : 0 ≤ left) (leftBound : left / 2 ≤ 64)
    (startPositive : 0 < (ordinaryRationalExp (left / 2) 64 24).1)
    (lengthBound : (left : ℝ) ≤ length)
    (bands : List MarkedSpectrumBand)
    (lastScale : ∀ band ∈ bands, 2 ^ band.lastPrime.log2 ≤ band.lastPrime) :
    markedSpectrumCost volume length bands ≤ (markedSpectrumRationalCost volume left bands : ℝ) := by
  let start := (ordinaryRationalExp (left / 2) 64 24).1
  let rationalTerm := fun band => (markedSpectrumRationalBand band : ℝ)
  let realTerm := fun band : MarkedSpectrumBand => (band.cardinality : ℝ) *
    ((band.logarithmTicks : ℝ) / 100000000 + band.absoluteTicks *
      (Real.log 105 / 2 + Real.log (band.lastPrime : ℝ)))
  have expBound := (ordinaryRationalExp_sound (div_nonneg leftNonnegative (by norm_num))
    leftBound (by decide) (by decide : 0 < (24 : ℕ)) ).1
  have startLe : (start : ℝ) ≤ Real.exp (length / 2) := by
    have first : (start : ℝ) ≤ Real.exp ((left : ℝ) / 2) := by
      simpa only [start, Rat.cast_div, Rat.cast_ofNat] using expBound
    have comparison := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right lengthBound (by norm_num : (0 : ℝ) ≤ 2))
    exact first.trans comparison
  have startRealPositive : (0 : ℝ) < start := by exact_mod_cast startPositive
  have costBound : Real.exp (-(length / 2)) ≤ 1 / (start : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le startRealPositive startLe
  have summed (parts : List MarkedSpectrumBand)
      (scaleParts : ∀ band ∈ parts, 2 ^ band.lastPrime.log2 ≤ band.lastPrime) :
      (parts.map realTerm).sum ≤ (parts.map rationalTerm).sum := by
    induction parts with
    | nil => simp
    | cons band tail ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (markedSpectrumBand_le_directed band (scaleParts band (by simp)))
        (ih fun part member => scaleParts part (List.mem_cons_of_mem _ member))
  have nonnegative (parts : List MarkedSpectrumBand)
      (scaleParts : ∀ band ∈ parts, 2 ^ band.lastPrime.log2 ≤ band.lastPrime) :
      0 ≤ (parts.map realTerm).sum := by
    induction parts with
    | nil => simp
    | cons band tail ih =>
      have powerPositive : 0 < (2 : ℕ) ^ band.lastPrime.log2 := by positivity
      have lastPositive : 1 ≤ band.lastPrime := powerPositive.trans_le (scaleParts band (by simp))
      have logLast : 0 ≤ Real.log (band.lastPrime : ℝ) := Real.log_nonneg (by exact_mod_cast lastPositive)
      have logHead : 0 ≤ Real.log (105 : ℝ) := Real.log_nonneg (by norm_num)
      have headCost : 0 ≤ realTerm band := by dsimp [realTerm]; positivity
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg headCost (ih fun part member => scaleParts part (List.mem_cons_of_mem _ member))
  have weighted := mul_le_mul costBound (summed bands lastScale) (nonnegative bands lastScale)
    (by positivity : 0 ≤ 1 / (start : ℝ))
  have scaled := mul_le_mul_of_nonneg_left weighted
    (by positivity : 0 ≤ (75 / 193 : ℝ) / (volume : ℝ))
  change (75 / 193 : ℝ) / volume * Real.exp (-(length / 2)) *
    (bands.map realTerm).sum ≤ _
  unfold markedSpectrumRationalCost
  push_cast
  simpa only [start, div_eq_mul_inv, one_div, one_mul, mul_assoc, List.map_map, Function.comp_def,
    rationalTerm] using scaled

#print axioms markedSpectrumCost_le_directed

end UnifiedSievePilot
