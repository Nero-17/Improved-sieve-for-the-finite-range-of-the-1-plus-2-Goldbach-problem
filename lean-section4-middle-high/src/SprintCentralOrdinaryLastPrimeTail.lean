import SprintCentralSievePrimeCount
import SprintCentralVolumeTicks

namespace UnifiedSievePilot

open Finset Real ChenSections

noncomputable section

set_option maxRecDepth 30000

/-- Exact inclusive prime count at an integer endpoint, used in the
large last-tested-prime price. -/
def centralOrdinaryClosedPrimeCount (endpoint : ℕ) : ℕ :=
  ((Icc 0 endpoint).filter Nat.Prime).card

private def centralLastSmallPrimeTicks (p : ℕ) : ℕ :=
  ((centralVolumePrimePrefix p).length.succ * 10^15 + (p^3 - 1)) / p^3

private theorem centralOrdinaryPrimeCount_prefix {endpoint : ℕ} (above : 2 ≤ endpoint)
    (covered : endpoint * endpoint ≤ PsiFinite.baseCover) :
    centralOrdinaryClosedPrimeCount endpoint = (centralVolumePrimePrefix endpoint).length + 1 := by
  have primeSet : (Icc 0 endpoint).filter Nat.Prime = insert 2 (centralVolumePrimePrefix endpoint).toFinset := by
    ext p
    simp only [mem_filter, mem_Icc, zero_le, true_and, mem_insert,
      List.mem_toFinset, centralVolumePrimePrefix_mem covered]
    constructor
    · rintro ⟨lower, prime⟩
      rcases eq_or_lt_of_le prime.two_le with equal | larger
      · exact Or.inl equal.symm
      · exact Or.inr ⟨prime, larger, lower⟩
    · rintro (rfl | ⟨prime, _, below⟩)
      · exact ⟨above, Nat.prime_two⟩
      · exact ⟨below, prime⟩
  have absent : 2 ∉ (centralVolumePrimePrefix endpoint).toFinset := by
    simp [centralVolumePrimePrefix_mem covered]
  unfold centralOrdinaryClosedPrimeCount
  rw [primeSet, card_insert_of_notMem absent, List.toFinset_card_of_nodup (centralVolumePrimePrefix_nodup endpoint)]

private theorem centralLastSmallPrimeTicks_upper {p : ℕ} (above : 252 ≤ p) (below : p ≤ 4000) :
    (centralOrdinaryClosedPrimeCount p : ℝ) / (p : ℝ)^3 ≤ (centralLastSmallPrimeTicks p : ℝ) / 10^15 := by
  have covered : p * p ≤ PsiFinite.baseCover :=
    (Nat.mul_le_mul below below).trans (by decide +kernel)
  have denominatorPositive : 0 < p^3 := pow_pos (by omega) 3
  have upper : (centralVolumePrimePrefix p).length.succ * 10^15 ≤
      centralLastSmallPrimeTicks p * p^3 := by
    let numerator := (centralVolumePrimePrefix p).length.succ * 10^15 + (p^3 - 1)
    have division := Nat.mod_add_div numerator (p^3)
    have residue := Nat.mod_lt numerator denominatorPositive
    unfold centralLastSmallPrimeTicks
    change _ ≤ (numerator / p^3) * p^3
    rw [mul_comm (numerator / p^3)]
    dsimp only [numerator] at division residue ⊢
    omega
  have compared := (Nat.cast_le (α := ℝ)).mpr upper
  push_cast at compared
  rw [centralOrdinaryPrimeCount_prefix (by omega) covered]
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  norm_num at compared ⊢
  exact compared

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem centralLastSmallPrimeTicks_total :
    (∑ p ∈ (centralVolumePrimePrefix 4000).toFinset.filter (fun p => 251 < p),
      centralLastSmallPrimeTicks p) ≤ 107967051300 := by decide +kernel

private theorem centralLastSmallPrimeTail_le {primes : Finset ℕ}
    (facts : ∀ p ∈ primes, p.Prime ∧ 251 < p ∧ p ≤ 4000) :
    (∑ p ∈ primes, ((centralOrdinaryClosedPrimeCount p : ℝ) / (p : ℝ)^3)) ≤ 0.000107968 := by
  have smaller : primes ⊆ (centralVolumePrimePrefix 4000).toFinset.filter (fun p => 251 < p) := by
    intro p member
    obtain ⟨prime, above, below⟩ := facts p member
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr ((centralVolumePrimePrefix_mem (by decide +kernel)).mpr
      ⟨prime, by omega, below⟩), above⟩
  calc
    _ ≤ ∑ p ∈ primes, (centralLastSmallPrimeTicks p : ℝ) / 10^15 :=
      sum_le_sum (fun p member => centralLastSmallPrimeTicks_upper
        (Nat.succ_le_of_lt (facts p member).2.1) (facts p member).2.2)
    _ ≤ ∑ p ∈ (centralVolumePrimePrefix 4000).toFinset.filter (fun p => 251 < p),
        (centralLastSmallPrimeTicks p : ℝ) / 10^15 :=
      sum_le_sum_of_subset_of_nonneg smaller (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← sum_div, ← Nat.cast_sum]
      have ticks : ((∑ p ∈ (centralVolumePrimePrefix 4000).toFinset.filter (fun p => 251 < p),
          centralLastSmallPrimeTicks p : ℕ) : ℝ) ≤ 107967051300 := by exact_mod_cast centralLastSmallPrimeTicks_total
      exact (div_le_div_of_nonneg_right ticks (by norm_num)).trans (by norm_num)

private theorem centralLastPrime_count_linear [GeneralizedRiemannHypothesis] {p : ℕ} (large : 4000 ≤ p) :
    (centralOrdinaryClosedPrimeCount p : ℝ) ≤ 0.15 * (p : ℝ) := by
  have above : (4000 : ℝ) ≤ p := by exact_mod_cast large
  have scale := ordinaryRationalLog_sound (input := 4000) (scale := 11) (by decide) 12
  have logBound : (8 : ℝ) ≤ log (p : ℝ) := by
    have anchor : (8 : ℝ) ≤ log (4000 : ℝ) := by
      exact ((Rat.cast_le (K := ℝ)).mpr
        (show (8 : ℚ) ≤ (ordinaryRationalLog 4000 11 12).1 by decide +kernel)).trans (by simpa using scale.1)
    exact anchor.trans (log_le_log (by norm_num) above)
  have count := sprintCentralPrimeCount_upper above
  rw [Nat.floor_natCast] at count
  have inverse : (1 : ℝ) / log (p : ℝ) ≤ 1/8 :=
    one_div_le_one_div_of_le (by norm_num) logBound
  have logPositive : 0 < log (p : ℝ) := (by norm_num : (0 : ℝ) < 8).trans_le logBound
  have expBound : (1 + 1.5 / log (p : ℝ)) ≤ 1 + 1.5 / 8 := by
    rw [← mul_one_div, ← mul_one_div]
    have times := mul_le_mul_of_nonneg_left inverse (show (0 : ℝ) ≤ 1.5 by norm_num)
    linarith only [times]
  have outside := mul_le_mul inverse expBound (by positivity) (by norm_num : (0 : ℝ) ≤ 1/8)
  have pPositive : 0 ≤ (p : ℝ) := by positivity
  have normalized := mul_le_mul_of_nonneg_left outside pPositive
  unfold centralOrdinaryClosedPrimeCount
  calc
    _ ≤ _ := count
    _ = (p : ℝ) * ((1 / log ↑p) * (1 + 1.5 / log ↑p)) := by ring
    _ ≤ (p : ℝ) * ((1 / 8) * (1 + 1.5 / 8)) := normalized
    _ ≤ _ := by linarith only [pPositive]

private theorem centralLastPrime_tail_telescope (top : ℕ) (ordered : 4000 ≤ top) :
    (∑ p ∈ Ioc 4000 top, (1 : ℝ) / (p : ℝ)^2) ≤ 1 / 4000 := by
  have once (p : ℕ) (above : 4000 < p) :
      (1 : ℝ) / (p : ℝ)^2 ≤ 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
    have large : (4000 : ℝ) < p := by exact_mod_cast above
    have positive : (0 : ℝ) < p := by linarith only [large]
    have before : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [large]
    calc
      _ ≤ 1 / (((p : ℝ) - 1) * p) := by
        apply one_div_le_one_div_of_le (mul_pos before positive)
        nlinarith only [positive]
      _ = _ := by field_simp [positive.ne', before.ne']; ring
  have byBlocks (count : ℕ) :
      (∑ p ∈ Ioc 4000 (4000 + count), ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ))) =
      1 / (4000 : ℝ) - 1 / ((4000 + count : ℕ) : ℝ) := by
    induction count with
    | zero => simp
    | succ count ih =>
      rw [Nat.add_succ, sum_Ioc_succ_top (by omega), ih]
      push_cast
      rw [show (4000 : ℝ) + (count : ℝ) + 1 - 1 = 4000 + count by ring]
      ring
  have telescopes := byBlocks (top - 4000)
  rw [Nat.add_sub_of_le ordered] at telescopes
  exact (sum_le_sum (fun p member => once p (mem_Ioc.mp member).1)).trans
    (telescopes.trans_le (sub_le_self _ (by positivity)))

/-- Explicit bound for the genuine tail over last tested primes beyond
251, below the harmonic-tail allowance in the manuscript. -/
theorem centralLastPrime_harmonic_tail [GeneralizedRiemannHypothesis] (primes : Finset ℕ)
    (facts : ∀ p ∈ primes, p.Prime ∧ 251 < p) :
    (∑ p ∈ primes, (centralOrdinaryClosedPrimeCount p : ℝ) / (p : ℝ)^3) ≤ 0.0001455 := by
  let lower := primes.filter (fun p => p ≤ 4000)
  let upper := primes.filter (fun p => ¬p ≤ 4000)
  have lowerBound : (∑ p ∈ lower, (centralOrdinaryClosedPrimeCount p : ℝ) / (p : ℝ)^3) ≤ 0.000107968 :=
    centralLastSmallPrimeTail_le (fun p member => ⟨(facts p (mem_filter.mp member).1).1,
      (facts p (mem_filter.mp member).1).2, (mem_filter.mp member).2⟩)
  have upperBound : (∑ p ∈ upper, (centralOrdinaryClosedPrimeCount p : ℝ) / (p : ℝ)^3) ≤ 0.15 / 4000 := by
    let maximum := max 4000 (upper.sup id)
    have included : upper ⊆ Ioc 4000 maximum := by
      intro p member
      exact mem_Ioc.mpr ⟨lt_of_not_ge (mem_filter.mp member).2,
        (le_sup (f := id) member).trans (le_max_right _ _)⟩
    have sumBound := (sum_le_sum_of_subset_of_nonneg included (fun _ _ _ => by positivity)).trans
      (centralLastPrime_tail_telescope maximum (le_max_left _ _))
    calc
      _ ≤ ∑ p ∈ upper, 0.15 * (1 / (p : ℝ)^2) := by
        apply sum_le_sum
        intro p member
        have large : 4000 < p := lt_of_not_ge (mem_filter.mp member).2
        have positive : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
        refine (div_le_div_of_nonneg_right (centralLastPrime_count_linear large.le) (by positivity)).trans_eq ?_
        field_simp [positive.ne']
      _ ≤ _ := by rw [← mul_sum, ← mul_one_div]; exact mul_le_mul_of_nonneg_left sumBound (by norm_num)
  have split := sum_filter_add_sum_filter_not primes (fun p => p ≤ 4000)
    (fun p => (centralOrdinaryClosedPrimeCount p : ℝ) / (p : ℝ)^3)
  change (∑ p ∈ lower, (centralOrdinaryClosedPrimeCount p : ℝ) / (p : ℝ)^3) +
    (∑ p ∈ upper, (centralOrdinaryClosedPrimeCount p : ℝ) / (p : ℝ)^3) = _ at split
  linarith only [lowerBound, upperBound, split]

#print axioms centralLastPrime_harmonic_tail

end
end UnifiedSievePilot
