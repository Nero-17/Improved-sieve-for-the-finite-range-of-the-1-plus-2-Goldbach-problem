import RowAssembly
import OrdinaryDirectedLog

namespace UnifiedSievePilot

open Real

/-- The representation in the finite and global theorems of the unified sieve. -/
def PrimeOrDistinctSemiprime (N : ℕ) : Prop :=
  (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q) ∨
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧ N = p + q * r)

/-- Strict gap for the actual scores on a closed interval of natural logarithms. -/
def SprintRangeMargin (left right : ℝ) : Prop :=
  ∀ N : ℕ, Even N → left ≤ log (N : ℝ) → log (N : ℝ) ≤ right →
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N

theorem sprintFiniteMargin
    (low : SprintRangeMargin 42.83 90)
    (middle : SprintRangeMargin 90 285)
    (upper : SprintRangeMargin 280 4600) :
    SprintRangeMargin 42.83 4600 := by
  intro N even lower upperBound
  by_cases inLow : log (N : ℝ) ≤ 90
  · exact low N even lower inLow
  by_cases inMiddle : log (N : ℝ) ≤ 285
  · exact middle N even (le_of_not_ge inLow) inMiddle
  · exact upper N even (by linarith [lt_of_not_ge inMiddle]) upperBound

/-- The finite theorem, including the strict gap and the exact prime factor
conclusion, from the three physical interval proofs. -/
theorem sprintFiniteTheorem
    (low : SprintRangeMargin 42.83 90)
    (middle : SprintRangeMargin 90 285)
    (upper : SprintRangeMargin 280 4600)
    {N : ℕ} (even : Even N) (lower : 42.83 ≤ log (N : ℝ)) (upperBound : log (N : ℝ) ≤ 4600) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      PrimeOrDistinctSemiprime N := by
  have margin := sprintFiniteMargin low middle upper N even lower upperBound
  have lengthPositive : 0 < log (N : ℝ) := (by norm_num : (0 : ℝ) < 42.83).trans_le lower
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthPositive)
  have positiveMargin : 0 < (3 / 10000 : ℝ) * sieveScale N :=
    mul_pos (by norm_num) (sieveScale_pos positive)
  have representation := representation_of_actual_scores lengthPositive
    (sub_pos.mp (positiveMargin.trans margin))
  exact ⟨margin, representation.prime_or_distinct_product⟩

/-- Exact directed rational logarithm check at the binary-verification cutoff. -/
theorem sprintBinaryCutoffLog : 42.83 < log (4000000000000000000 : ℝ) := by
  have lower := (ordinaryRationalLog_sound (input := 4000000000000000000) (scale := 61)
    (by decide : 2 ^ 61 ≤ (4000000000000000000 : ℕ)) 8).1
  have rounded :
      (4283 / 100 : ℚ) < (ordinaryRationalLog 4000000000000000000 61 8).1 := by
    decide +kernel
  have roundedReal :
      (42.83 : ℝ) < ((ordinaryRationalLog 4000000000000000000 61 8).1 : ℝ) := by
    have exactCast :
        ((4283 / 100 : ℚ) : ℝ) < ((ordinaryRationalLog 4000000000000000000 61 8).1 : ℝ) := by
      exact_mod_cast rounded
    have decimal : ((4283 / 100 : ℚ) : ℝ) = (42.83 : ℝ) := by norm_num
    simpa only [decimal] using exactCast
  exact roundedReal.trans_le (by exact_mod_cast lower)

theorem sprintLog_gt_of_binaryCutoff_lt {N : ℕ} (higher : 4000000000000000000 < N) :
    42.83 < log (N : ℝ) := by
  have cutoffPositive : (0 : ℝ) < 4000000000000000000 := by norm_num
  exact sprintBinaryCutoffLog.trans (Real.log_lt_log cutoffPositive (by exact_mod_cast higher))

/-- The earlier finite-range and half-line results imply the 476 handoff lemma. -/
theorem sprintEarlierHandoff
    (earlierFinite : ∀ N : ℕ, Even N → 43 ≤ log (N : ℝ) → log (N : ℝ) ≤ 4600 →
      PrimeOrDistinctSemiprime N)
    (halfLine : ∀ N : ℕ, Even N → 4600 ≤ log (N : ℝ) → PrimeOrDistinctSemiprime N)
    {N : ℕ} (even : Even N) (lower : 476 ≤ log (N : ℝ)) :
    PrimeOrDistinctSemiprime N := by
  by_cases belowHandoff : log (N : ℝ) ≤ 4600
  · exact earlierFinite N even (by linarith) belowHandoff
  · exact halfLine N even (le_of_not_ge belowHandoff)

/-- Global interval assembly at either handoff. The binary verification is a
separate input with its precise even range and exact prime witnesses. -/
theorem sprintGlobal_of_handoff {handoff : ℝ}
    (binary : ∀ N : ℕ, Even N → 4 ≤ N → N ≤ 4000000000000000000 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q)
    (finite : ∀ N : ℕ, Even N → 42.83 ≤ log (N : ℝ) → log (N : ℝ) ≤ handoff →
      PrimeOrDistinctSemiprime N)
    (large : ∀ N : ℕ, Even N → handoff ≤ log (N : ℝ) → PrimeOrDistinctSemiprime N)
    {N : ℕ} (atLeastFour : 4 ≤ N) (even : Even N) :
    PrimeOrDistinctSemiprime N := by
  by_cases small : N ≤ 4000000000000000000
  · exact Or.inl (binary N even atLeastFour small)
  have lower := (sprintLog_gt_of_binaryCutoff_lt (lt_of_not_ge small)).le
  by_cases inFinite : log (N : ℝ) ≤ handoff
  · exact finite N even lower inFinite
  · exact large N even (le_of_not_ge inFinite)

theorem sprintGlobalTheorem
    (binary : ∀ N : ℕ, Even N → 4 ≤ N → N ≤ 4000000000000000000 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q)
    (low : SprintRangeMargin 42.83 90)
    (middle : SprintRangeMargin 90 285)
    (upper : SprintRangeMargin 280 4600)
    (large : ∀ N : ℕ, Even N → 4600 ≤ log (N : ℝ) → PrimeOrDistinctSemiprime N)
    {N : ℕ} (atLeastFour : 4 ≤ N) (even : Even N) :
    PrimeOrDistinctSemiprime N :=
  sprintGlobal_of_handoff binary
    (fun _ even lower upperBound => (sprintFiniteTheorem low middle upper even lower upperBound).2)
    large atLeastFour even

#print axioms sprintFiniteTheorem
#print axioms sprintBinaryCutoffLog
#print axioms sprintEarlierHandoff
#print axioms sprintGlobalTheorem

end UnifiedSievePilot
