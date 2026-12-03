import RosserMissingPrimes
import Mathlib.Tactic.FieldSimp

namespace UnifiedSievePilot

noncomputable section

private theorem actualLabelPass_subtract_selected (labels : ℕ → ℝ) (capacity : ℝ)
    (preceding : List ℕ) (chosen prime : ℕ) :
    actualLabelPass labels capacity (preceding ++ [chosen]) prime =
      actualLabelPass labels (capacity - labels chosen) preceding prime := by
  classical
  unfold actualLabelPass
  have comparison : ((preceding ++ [chosen]).map labels).sum + 3 * labels prime < capacity ↔
      (preceding.map labels).sum + 3 * labels prime < capacity - labels chosen := by
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, add_zero]
    constructor <;> intro ordered <;> linarith only [ordered]
  by_cases passes : ((preceding ++ [chosen]).map labels).sum + 3 * labels prime < capacity
  · simp only [passes, comparison.mp passes, decide_true]
  · have residualFails : ¬ (preceding.map labels).sum + 3 * labels prime < capacity - labels chosen :=
      fun residualPass => passes (comparison.mpr residualPass)
    simp only [passes, residualFails, decide_false]

private theorem rejectedMass_subtract_selected (density labels : ℕ → ℝ) (capacity : ℝ)
    (primes preceding : List ℕ) (chosen : ℕ) :
    rejectedMass density (actualLabelPass labels capacity) primes (preceding ++ [chosen]) =
      rejectedMass density (actualLabelPass labels (capacity - labels chosen)) primes preceding := by
  induction primes generalizing preceding with
  | nil => rfl
  | cons prime tail ih =>
    have extended : prime :: (preceding ++ [chosen]) = (prime :: preceding) ++ [chosen] := rfl
    simp only [rejectedMass, extended, ih, actualLabelPass_subtract_selected]

/-- The two physical gap corrections after dividing by the survival product. -/
def normalizedRosserFixedGap (density labels : ℕ → ℝ) (capacity : ℝ) (primes : List ℕ) : ℝ × ℝ :=
  let rejected := rejectedMass density (actualLabelPass labels capacity) primes []
  (rejected.1 / sieveProduct density primes, rejected.2 / sieveProduct density primes)

/-- The exact largest-prime split of the cutoff-dependent, normalized
Rosser gap. On passing the new label the smaller list has residual level
`capacity - labels largest` and the other parity. -/
theorem normalizedRosserFixedGap_cons (density labels : ℕ → ℝ) (capacity : ℝ)
    (largest : ℕ) (primes : List ℕ) (tailPositive : 0 < sieveProduct density primes)
    (densityBelow : density largest < 1) :
    (normalizedRosserFixedGap density labels capacity (largest :: primes)).1 =
      ((normalizedRosserFixedGap density labels capacity primes).1 + density largest *
        (if 3 * labels largest < capacity then
          (normalizedRosserFixedGap density labels (capacity - labels largest) primes).2 else 1)) /
          (1 - density largest) ∧
    (normalizedRosserFixedGap density labels capacity (largest :: primes)).2 =
      ((normalizedRosserFixedGap density labels capacity primes).2 + density largest *
        (normalizedRosserFixedGap density labels (capacity - labels largest) primes).1) /
          (1 - density largest) := by
  have residual := rejectedMass_subtract_selected density labels capacity primes [] largest
  change rejectedMass density (actualLabelPass labels capacity) primes [largest] = _ at residual
  have positiveFactor : 0 < 1 - density largest := sub_pos.mpr densityBelow
  simp only [normalizedRosserFixedGap, rejectedMass, sieveProduct, residual,
    actualLabelPass, List.map_nil, List.sum_nil, zero_add, decide_eq_true_eq]
  constructor
  · by_cases pass : 3 * labels largest < capacity <;>
      simp only [pass, ite_true, ite_false] <;>
      field_simp [tailPositive.ne', positiveFactor.ne']
  · field_simp [tailPositive.ne', positiveFactor.ne']

/-- Drawing one unrelated prime leaves the smaller-list gap unchanged. -/
theorem normalizedRosserFixedGap_congr {density left right : ℕ → ℝ} (capacity : ℝ)
    (primes : List ℕ) (agree : ∀ prime ∈ primes, left prime = right prime) :
    normalizedRosserFixedGap density left capacity primes =
      normalizedRosserFixedGap density right capacity primes := by
  have aux (source selected : List ℕ)
      (agreeOn : ∀ prime, prime ∈ source ∨ prime ∈ selected → left prime = right prime) :
      rejectedMass density (actualLabelPass left capacity) source selected =
        rejectedMass density (actualLabelPass right capacity) source selected := by
    induction source generalizing selected with
    | nil => rfl
    | cons p tail ih =>
      have skip := ih selected (fun q h => agreeOn q (h.imp (List.mem_cons_of_mem p) id))
      have take := ih (p :: selected) (fun q h => by
        rcases h with member | member
        · exact agreeOn q (Or.inl (List.mem_cons_of_mem p member))
        · rcases List.mem_cons.mp member with rfl | member
          · exact agreeOn q (Or.inl (by simp))
          · exact agreeOn q (Or.inr member))
      have pass : actualLabelPass left capacity selected p = actualLabelPass right capacity selected p := by
        have mapEq : selected.map left = selected.map right :=
          List.map_congr_left (fun q member => agreeOn q (Or.inr member))
        have atHead := agreeOn p (Or.inl (by simp))
        simp only [actualLabelPass, mapEq, atHead]
      simp only [rejectedMass, skip, take, pass]
  unfold normalizedRosserFixedGap
  rw [aux primes [] (fun prime membership => agree prime (by simpa using membership))]

#print axioms normalizedRosserFixedGap_cons
#print axioms normalizedRosserFixedGap_congr

end

end UnifiedSievePilot
