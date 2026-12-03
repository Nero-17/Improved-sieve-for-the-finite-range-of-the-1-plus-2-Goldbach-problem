import SprintCentralSievePrimeCount
import SprintCentralVolumeTicks

namespace UnifiedSievePilot

open Finset Real ChenSections

open private centralCount_theta_coarse from SprintCentralSievePrimeCount

noncomputable section

private def centralOrdinary_thetaTick (p : ℕ) : ℤ :=
  ⌈(10^6 : ℚ) * (ordinaryRationalLog p (Nat.log2 p) 9).2⌉

private def centralOrdinary_smallThetaPrimes (endpoint : ℕ) : Finset ℕ :=
  insert 2 (centralVolumePrimePrefix endpoint).toFinset

private def centralOrdinary_smallThetaTicks (endpoint : ℕ) : ℤ :=
  ∑ p ∈ centralOrdinary_smallThetaPrimes endpoint, centralOrdinary_thetaTick p

private theorem centralOrdinary_smallThetaPrimes_eq {endpoint : ℕ} (lower : 2 ≤ endpoint)
    (covered : endpoint * endpoint ≤ PsiFinite.baseCover) :
    centralOrdinary_smallThetaPrimes endpoint = (Icc 0 endpoint).filter Nat.Prime := by
  ext p
  simp only [centralOrdinary_smallThetaPrimes, mem_insert, List.mem_toFinset,
    centralVolumePrimePrefix_mem covered, mem_filter, mem_Icc, zero_le, true_and]
  constructor
  · rintro (rfl | ⟨prime, _, below⟩)
    · exact ⟨lower, Nat.prime_two⟩
    · exact ⟨below, prime⟩
  · rintro ⟨below, prime⟩
    rcases eq_or_lt_of_le prime.two_le with equal | newer
    · exact Or.inl equal.symm
    · exact Or.inr ⟨prime, newer, below⟩

private theorem centralOrdinary_smallThetaTicks_upper {endpoint : ℕ} (lower : 2 ≤ endpoint) (small : endpoint < 1600) :
    Chebyshev.theta (endpoint : ℝ) ≤ (centralOrdinary_smallThetaTicks endpoint : ℝ) / 10^6 := by
  have covered : endpoint * endpoint ≤ PsiFinite.baseCover :=
    (Nat.mul_le_mul small.le small.le).trans (by decide +kernel)
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, ← centralOrdinary_smallThetaPrimes_eq lower covered]
  unfold centralOrdinary_smallThetaTicks
  rw [Int.cast_sum, sum_div]
  apply sum_le_sum
  intro p member
  rw [centralOrdinary_smallThetaPrimes_eq lower covered] at member
  have dyadic := Nat.log2_self_le (mem_filter.mp member).2.ne_zero
  have logarithm := (ordinaryRationalLog_sound (input := p) (scale := Nat.log2 p) dyadic 9).2
  have rounded := Int.le_ceil ((10^6 : ℚ) * (ordinaryRationalLog p (Nat.log2 p) 9).2)
  have realRounding := (Rat.cast_le (K := ℝ)).mpr rounded
  push_cast at realRounding
  apply logarithm.trans
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10^6)).mpr
  simpa [centralOrdinary_thetaTick, mul_comm] using realRounding

private def centralOrdinary_thetaGrid : ℕ → List ℕ → Bool
  | first, [] => first == 1600
  | first, last :: rest => decide (2 ≤ last) && decide (last < 1600) &&
      decide ((centralOrdinary_smallThetaTicks last : ℚ) / 10^6 ≤ 1.02 * (first : ℚ)) &&
      centralOrdinary_thetaGrid (last + 1) rest

private theorem centralOrdinary_thetaGrid_sound {first : ℕ} {rights : List ℕ}
    (checked : centralOrdinary_thetaGrid first rights = true) {point : ℕ} (lower : first ≤ point)
    (upper : point < 1600) :
    Chebyshev.theta (point : ℝ) ≤ 1.02 * (point : ℝ) := by
  induction rights generalizing first with
  | nil =>
    have final : first = 1600 := by simpa [centralOrdinary_thetaGrid] using checked
    omega
  | cons last rest recurse =>
    simp only [centralOrdinary_thetaGrid, Bool.and_eq_true, and_assoc, decide_eq_true_eq] at checked
    obtain ⟨minimum, maximum, cell, more⟩ := checked
    by_cases before : point ≤ last
    · have mass := (Chebyshev.theta_mono (by exact_mod_cast before : (point : ℝ) ≤ last)).trans
        (centralOrdinary_smallThetaTicks_upper minimum maximum)
      have cap := (Rat.cast_le (K := ℝ)).mpr cell
      push_cast at cap
      exact mass.trans (cap.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lower) (by norm_num)))
    · exact recurse more (by omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem centralOrdinary_thetaGrid_verified :
    centralOrdinary_thetaGrid 2
      [4, 6, 10, 16, 22, 30, 40, 52, 66, 78, 96, 108, 126, 148, 172, 192, 222, 250, 276, 306, 346, 382,
       420, 456, 490, 540, 592, 640, 682, 732, 786, 838, 886, 946, 1012, 1068, 1122, 1192, 1276, 1360, 1446, 1522, 1599] = true := by
  decide +kernel

/-- A uniform true prime-logarithm count sufficient for the ordinary
Rosser product sums. -/
theorem centralOrdinary_theta_bound [GeneralizedRiemannHypothesis] {x : ℝ} (nonnegative : 0 ≤ x) :
    Chebyshev.theta x ≤ 1.02 * x := by
  by_cases wide : 4000 ≤ x
  · exact centralCount_theta_coarse wide
  by_cases medium : 1600 ≤ x
  · have sqrtLarge : (40 : ℝ) ≤ sqrt x := (le_sqrt (by norm_num) nonnegative).mpr
      (by norm_num; exact medium)
    have scaled := mul_le_mul_of_nonneg_right sqrtLarge (sqrt_nonneg x)
    rw [mul_self_sqrt nonnegative] at scaled
    have psi := (abs_le.mp (PsiFinite.psi_abs_sub_le_four_fifths_sqrt_to_one_billion
      (by linarith only [medium] : (1500 : ℝ) ≤ x) (by linarith only [lt_of_not_ge wide] : x ≤ (10 : ℝ)^9))).2
    linarith only [psi, scaled, Chebyshev.theta_le_psi x]
  have small : ⌊x⌋₊ < 1600 := (Nat.floor_lt nonnegative).mpr (by exact_mod_cast lt_of_not_ge medium)
  have exactFloor : Chebyshev.theta x = Chebyshev.theta (⌊x⌋₊ : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
  by_cases above : 2 ≤ ⌊x⌋₊
  · rw [exactFloor]
    exact (centralOrdinary_thetaGrid_sound centralOrdinary_thetaGrid_verified above small).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le nonnegative) (by norm_num))
  have setEmpty : ((Icc 0 ⌊x⌋₊).filter Nat.Prime) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p member
    have upper := (mem_Icc.mp (mem_filter.mp member).1).2
    have lower := (mem_filter.mp member).2.two_le
    omega
  rw [Chebyshev.theta_eq_sum_Icc, setEmpty, sum_empty]
  positivity

#print axioms centralOrdinary_theta_bound

end
end UnifiedSievePilot

