import ChenSections.LowerOrdinaryProofCoefficients
import ChenSections.LowerOrdinaryProofAggregationDirect
import ChenSections.LowerOrdinaryProofSampleRows
import ChenSections.LowerOrdinaryProofMetadata

/-! Section 2's actual ordinary prime score follows from two explicit
primitive character estimates, at the precise original quadratic weight. -/

namespace ChenSections.LowerOrdinaryProof
open LowerArithmetic LowerRowProof Manuscript PrimitiveCharacters
open scoped BigOperators Classical
noncomputable section

def lowerPrimitiveEstimate (N : ℕ) : Prop :=
  ∀ S ∈ (LowerOrdinary.firstCellSievePrimes N).powerset, ∀ χ ∈ primitiveFamily (headLevel S),
    ‖fullColumn N (headLevel S) χ - (if S=∅ then (N : ℂ)/6 else 0)‖ ≤
      Real.sqrt N*((50/193)*Real.log (headLevel S)-1/16+(if S=∅ then 0.6 else 0)) + 2

def outerPrimitiveEstimates (N : ℕ) : Prop :=
  ∀ r ∈ firstRows++squareRows, r.sampled=false → ∀ q : ℕ, q.Prime → ¬q ∣ N →
    (r.u : ℝ)<Real.log q → Real.log q ≤ (r.w : ℝ) →
    fullOuterCharacterEstimate N q r.j (headBlock r ∩ LowerOrdinary.firstCellSievePrimes N)
      (tailSet r ∩ LowerOrdinary.firstCellSievePrimes N)

/-- This is the actual ordinary finite prime score, with the proper
prime powers and unit removed. Only the two complete primitive-character
analytic estimates remain as arguments. -/
theorem ordinaryPrimeScore_of_quadratic_estimates (N : ℕ) (he : Even N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 43)
    (hLower : lowerPrimitiveEstimate N) (hUpper : outerPrimitiveEstimates N) :
    0.19019*(((N : ℝ)/6)*lowerProduct N) < ordinaryPrimeScore N := by
  have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hlo)
  have hlogN := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
  have hscale : 0 ≤ (N : ℝ)/6*lowerProduct N := mul_nonneg (by positivity) (lowerProduct_pos N).le
  apply ordinary_score_of_local_estimates hN he hlo hhi hLower
  · intro q hq
    obtain ⟨r,hr,hu,hw,hval⟩ := first_index_row hq
    obtain ⟨hp,hcut,hmed⟩ := mem_firstIndices hq
    have hlarge := large_of_prime_above_cutoff hp hcut
    have hposlog : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hall : r ∈ firstRows++squareRows := List.mem_append_left _ hr
    obtain ⟨hj,hsamp⟩ := first_row_metadata hr
    rw [hval]
    by_cases hdiv : q ∣ N
    · rw [(outer_prime_divisor_zero hp hdiv).1]
      exact add_nonneg (mul_nonneg hscale (div_nonneg (table_weight_nonnegative hall hposlog) (Nat.cast_nonneg q))) (by positivity)
    · have h := regular_row_bound hN hlo hhi hp hlarge hall hsamp (Or.inl hj) hdiv
        (hUpper r hall hsamp q hp hdiv hu hw)
      simpa only [hj,pow_one] using h
  · intro q hq
    obtain ⟨r,hr,hu,hw,hval⟩ := square_index_row hhi hq
    have hh := (Finset.mem_filter.mp hq).1
    have hp := mem_allIndices hh
    simp only [allIndices,LowerCounting.sievePrimes,Finset.mem_filter] at hh
    have hlarge := large_of_prime_above_cutoff hp hh.2.2.1
    have hodd := hp.odd_of_ne_two (show q ≠ 2 by omega)
    have hposlog : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hall : r ∈ firstRows++squareRows := List.mem_append_right _ hr
    obtain ⟨hj,hwindow⟩ := square_row_metadata hr
    have hnoise : 0 ≤ (if (q : ℝ) ≤ mediumCutoff then 15*(Real.log N/4) else 0) := by split <;> positivity
    rw [hval]
    by_cases hsamp : r.sampled=true
    · have hrw : r.coeff = oddMultiples := by simp [Row.coeff,hsamp]
      rw [hj,hrw]
      exact le_trans (sampled_square_row hN he hhi hp hodd) (le_add_of_nonneg_right hnoise)
    · have hf : r.sampled=false := Bool.eq_false_iff.mpr hsamp
      have hwr : (r.w : ℝ) ≤ ((243/16 : ℚ) : ℝ) := Rat.cast_le.mpr (hwindow.resolve_left hsamp)
      push_cast at hwr
      have hmed : (q : ℝ) ≤ mediumCutoff := (Real.log_le_iff_le_exp
        (show 0 < (q : ℝ) by exact_mod_cast hp.pos)).mp (hw.trans hwr)
      rw [ite_eq_left hmed]
      by_cases hdiv : q ∣ N
      · rw [(outer_prime_divisor_zero hp hdiv).2]
        exact add_nonneg (add_nonneg (mul_nonneg hscale
          (div_nonneg (table_weight_nonnegative hall hposlog) (Nat.cast_nonneg q))) (by positivity)) (by positivity)
      · have h := regular_row_bound hN hlo hhi hp hlarge hall hf (Or.inr hj) hdiv
          (hUpper r hall hf q hp hdiv hu hw)
        rw [hj,pow_two] at h
        rw [hj]
        linarith

end
end ChenSections.LowerOrdinaryProof
