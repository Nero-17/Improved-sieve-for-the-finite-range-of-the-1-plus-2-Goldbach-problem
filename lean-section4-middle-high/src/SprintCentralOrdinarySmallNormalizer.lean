import SprintChordSquare
import SprintCentralVolumeTicks

namespace UnifiedSievePilot

open Finset Real

private def centralSmallSquareIndices (radius : ℕ) : Finset ℕ :=
  (range (radius + 1)).filter fun n =>
    0 < n ∧ n.Coprime 30 ∧ n.primeFactorsList.Nodup

private theorem centralSmallSquareIndices_eq (radius : ℕ) :
    centralSmallSquareIndices radius = sprintChordSquareSupport (radius : ℝ) radius := by
  ext n
  simp only [centralSmallSquareIndices, sprintChordSquareSupport, mem_filter, mem_range,
    Nat.floor_natCast]
  constructor
  · rintro ⟨below, positive, coprime, distinct⟩
    refine ⟨below, (Nat.squarefree_iff_nodup_primeFactorsList positive.ne').mpr distinct, coprime, ?_⟩
    intro p factor
    exact_mod_cast (Nat.le_of_dvd positive (Nat.dvd_of_mem_primeFactors factor)).trans (Nat.lt_succ_iff.mp below)
  · rintro ⟨below, squarefree, coprime, _⟩
    exact ⟨below, Nat.pos_of_ne_zero squarefree.ne_zero, coprime,
      (Nat.squarefree_iff_nodup_primeFactorsList squarefree.ne_zero).mp squarefree⟩

private def centralSmallSquareFactor (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (p - 2)

private theorem centralSmallSquareFactor_eq (n : ℕ) :
    (centralSmallSquareFactor n : ℝ) = sprintChordSquareFactor n := by
  unfold centralSmallSquareFactor sprintChordSquareFactor
  rw [Nat.cast_prod]
  exact prod_congr rfl (fun p factor => Nat.cast_sub (Nat.prime_of_mem_primeFactors factor).two_le)

private def centralSmallSquareTicks (radius : ℕ) : ℕ :=
  ∑ n ∈ centralSmallSquareIndices radius, 10^9 / centralSmallSquareFactor n

private theorem centralSmallSquareTicks_le (radius : ℕ) :
    ((centralSmallSquareTicks radius : ℝ) / 10^9) -
        (centralSmallSquareIndices radius).card / (radius : ℝ) ≤
      sprintChordSquareNormalizer (radius : ℝ) radius := by
  unfold sprintChordSquareNormalizer
  rw [← centralSmallSquareIndices_eq]
  simp only [sprintChordSquareCoefficient, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [mul_one_div]
  apply sub_le_sub_right
  unfold centralSmallSquareTicks
  rw [Nat.cast_sum, sum_div]
  apply sum_le_sum
  intro n member
  have fixed := Nat.cast_div_le (m := 10^9) (n := centralSmallSquareFactor n) (α := ℝ)
  rw [centralSmallSquareFactor_eq] at fixed
  apply (div_le_iff₀ (show (0 : ℝ) < 10^9 by norm_num)).mpr
  simpa only [Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_mul_div, one_mul] using fixed

private def centralSmallSquareCellChecked (left right : ℕ) : Bool :=
  decide (0 < left) && decide (0 < right) && decide (2 ^ Nat.log2 right ≤ right) &&
    decide ((2 : ℚ) * (ordinaryRationalLog right (Nat.log2 right) 9).2 + 2.49 ≤
      7.01 * ((centralSmallSquareTicks left : ℚ) / 10^9 -
        (centralSmallSquareIndices left).card / (left : ℚ)))

private theorem centralSmallSquareCell_sound {left right : ℕ}
    (checked : centralSmallSquareCellChecked left right = true)
    {radius ceiling : ℝ} (below : (left : ℝ) ≤ radius) (above : radius ≤ (right : ℝ))
    (cutoff : (left : ℝ) ≤ ceiling) :
    2 * log radius + 2.49 ≤ 7.01 * sprintChordSquareNormalizer radius ceiling := by
  simp only [centralSmallSquareCellChecked, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at checked
  obtain ⟨leftPositive, rightPositive, dyadic, bound⟩ := checked
  have leftReal : (0 : ℝ) < left := Nat.cast_pos.mpr leftPositive
  have signed : (2 : ℝ) * ((ordinaryRationalLog right (Nat.log2 right) 9).2 : ℝ) + 2.49 ≤
      7.01 * ((centralSmallSquareTicks left : ℝ) / 10^9 -
        (centralSmallSquareIndices left).card / (left : ℝ)) := by
    have casted := (Rat.cast_le (K := ℝ)).mpr bound
    push_cast at casted
    norm_num at casted ⊢
    exact casted
  have logBound := (ordinaryRationalLog_sound (input := right) (scale := Nat.log2 right) dyadic 9).2
  have logRight : log radius ≤ ((ordinaryRationalLog right (Nat.log2 right) 9).2 : ℝ) :=
    (log_le_log (leftReal.trans_le below) above).trans (by simpa using logBound)
  have normalizer := (centralSmallSquareTicks_le left).trans
    (sprintChordSquareNormalizer_mono leftReal below cutoff)
  linarith only [signed, logRight, normalizer]

private def centralSmallSquareGridCheck : ℕ → List ℕ → Bool
  | left, [] => left == 835
  | left, right :: rest => centralSmallSquareCellChecked left right && centralSmallSquareGridCheck right rest

private theorem centralSmallSquareGrid_sound {left : ℕ} {rights : List ℕ}
    (checked : centralSmallSquareGridCheck left rights = true)
    {radius ceiling : ℝ} (inside : radius ∈ Set.Ico (left : ℝ) 835) (cutoff : (835 : ℝ) ≤ ceiling) :
    2 * log radius + 2.49 ≤ 7.01 * sprintChordSquareNormalizer radius ceiling := by
  induction rights generalizing left with
  | nil =>
    have final : left = 835 := by simpa [centralSmallSquareGridCheck] using checked
    subst left
    exact (not_lt_of_ge inside.1 inside.2).elim
  | cons right rest recurse =>
    simp only [centralSmallSquareGridCheck, Bool.and_eq_true] at checked
    by_cases below : radius ≤ (right : ℝ)
    · exact centralSmallSquareCell_sound checked.1 inside.1 below (inside.1.trans (inside.2.le.trans cutoff))
    · exact recurse checked.2 ⟨(lt_of_not_ge below).le, inside.2⟩

private def centralSmallSquareRights : List ℕ :=
  [208,216,224,232,241,250,260,270,280,291,302,314,326,339,352,366,380,395,410,
    426,443,460,478,497,516,536,557,579,602,626,651,677,704,732,761,791,822,835]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem centralSmallSquareGrid_verified : centralSmallSquareGridCheck 200 centralSmallSquareRights = true := by
  decide +kernel

/-- Directed bounds on the actual squarefree Selberg denominator for all
real radii from 200 to 835. The cutoff contains the entire small wheel. -/
theorem centralOrdinary_smallSquareNormalizer {radius ceiling : ℝ}
    (inside : radius ∈ Set.Ico (200 : ℝ) 835) (cutoff : (835 : ℝ) ≤ ceiling) :
    2 * log radius + 2.49 ≤ 7.01 * sprintChordSquareNormalizer radius ceiling :=
  centralSmallSquareGrid_sound centralSmallSquareGrid_verified (by exact_mod_cast inside) cutoff

#print axioms centralOrdinary_smallSquareNormalizer

end UnifiedSievePilot
