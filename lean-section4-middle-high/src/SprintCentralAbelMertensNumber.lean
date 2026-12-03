import ChenSections.LowerRowProofMertensBase
import PilotFinitePsiBillion

namespace UnifiedSievePilot

open Finset Real ChenSections.LowerRowProof

noncomputable section

private theorem centralMertens_loss_ge_terms (prime : ℕ) (property : prime.Prime) (count : ℕ) :
    (∑ k ∈ range count, (1 / (prime : ℝ)) ^ (k + 2) / ((k : ℝ) + 2)) ≤ primeLoss prime := by
  have large : (1 : ℝ) < prime := by exact_mod_cast property.one_lt
  have positive : 0 < (prime : ℝ) := zero_lt_one.trans large
  have reciprocalLt : |1 / (prime : ℝ)| < 1 := by
    rw [abs_of_pos (by positivity)]
    exact (div_lt_one positive).2 large
  have logarithm := Real.hasSum_pow_div_log_of_abs_lt_one reciprocalLt
  have truncated := logarithm.summable.sum_le_tsum (range (count + 1)) (by intros; positivity)
  rw [logarithm.tsum_eq, Finset.sum_range_succ'] at truncated
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, zero_add, pow_one, div_one] at truncated
  rw [primeLoss, if_pos property]
  have reorganize :
      (∑ k ∈ range count, (1 / (prime : ℝ)) ^ (k + 1 + 1) / ((k : ℝ) + 1 + 1)) =
        ∑ k ∈ range count, (1 / (prime : ℝ)) ^ (k + 2) / ((k : ℝ) + 2) := by
    apply sum_congr rfl
    intro k _
    rw [show k + 1 + 1 = k + 2 by omega]
    congr 1
    ring
  rw [reorganize] at truncated
  linarith only [truncated]

private def centralMertens_baseUnit (prime : ℕ) : ℕ :=
  ∑ k ∈ range 17, 10^12 / ((k + 2) * prime^(k + 2))

private theorem centralMertens_baseUnit_le (prime : ℕ) (property : prime.Prime) :
    (centralMertens_baseUnit prime : ℝ) / 10^12 ≤ primeLoss prime := by
  unfold centralMertens_baseUnit
  rw [Nat.cast_sum, Finset.sum_div]
  apply le_trans _ (centralMertens_loss_ge_terms prime property 17)
  apply sum_le_sum
  intro k _
  have directed := Nat.cast_div_le (m := 10^12) (n := (k + 2) * prime ^ (k + 2)) (α := ℝ)
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 10^12)).2
  convert directed using 1
  push_cast
  simp only [div_pow, one_pow, div_div]
  field_simp
  <;> ring

private def centralMertens_notePrimes : List ℕ :=
  2 :: PsiFinite.basePrimes.takeWhile (fun prime => decide (prime ≤ 4500))

private theorem centralMertens_notePrimes_nodup : centralMertens_notePrimes.Nodup := by
  have sublist := List.takeWhile_sublist (p := fun prime => decide (prime ≤ 4500))
    (l := PsiFinite.basePrimes)
  apply List.nodup_cons.mpr
  constructor
  · intro hasTwo
    have odd := (PsiFinite.baseFacts.prime 2 (sublist.subset hasTwo)).2
    norm_num at odd
  · exact (PsiFinite.baseFacts.sorted.imp fun less => ne_of_lt less).sublist sublist

private theorem centralMertens_notePrimes_prime {prime : ℕ}
    (membership : prime ∈ centralMertens_notePrimes) : prime.Prime := by
  rcases List.mem_cons.mp membership with rfl | afterTwo
  · exact Nat.prime_two
  · have sublist := List.takeWhile_sublist (p := fun prime => decide (prime ≤ 4500))
      (l := PsiFinite.basePrimes)
    exact (PsiFinite.baseFacts.prime prime (sublist.subset afterTwo)).1

private def centralMertens_basePrimes : List ℕ :=
  centralMertens_notePrimes.filter (fun prime => decide (prime ≤ 1536))

private def centralMertens_extraPrimes : List ℕ :=
  centralMertens_notePrimes.filter (fun prime => decide (1536 < prime))

private def centralMertens_extraUnit (prime : ℕ) : ℕ := 10^15 / (2 * prime^2)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem centralMertens_baseUnits_lower :
    315679077639 ≤ (centralMertens_basePrimes.map centralMertens_baseUnit).sum := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem centralMertens_extraUnits_lower :
    27000000000 ≤ (centralMertens_extraPrimes.map centralMertens_extraUnit).sum := by
  decide +kernel

private theorem centralMertens_extraUnit_le (prime : ℕ) (property : prime.Prime) :
    (centralMertens_extraUnit prime : ℝ) / 10^15 ≤ primeLoss prime := by
  have estimate := centralMertens_loss_ge_terms prime property 1
  norm_num [Finset.sum_range_succ] at estimate
  apply le_trans _ estimate
  have directed := Nat.cast_div_le (m := 10^15) (n := 2 * prime^2) (α := ℝ)
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 10^15)).2
  unfold centralMertens_extraUnit
  convert directed using 1
  push_cast
  field_simp
  <;> ring

/-- Rigorous upper bound used to turn the archived 0.26157 baseline into the
required short-prime one-sided allowance. -/
theorem centralMertensConstant_le : meisselMertensConstant ≤ 0.261512 := by
  have baseNodup : centralMertens_basePrimes.Nodup :=
    centralMertens_notePrimes_nodup.filter _
  have extraNodup : centralMertens_extraPrimes.Nodup :=
    centralMertens_notePrimes_nodup.filter _
  have separate : Disjoint centralMertens_basePrimes.toFinset centralMertens_extraPrimes.toFinset := by
    apply Finset.disjoint_left.mpr
    intro prime old extra
    simp only [List.mem_toFinset, centralMertens_basePrimes, centralMertens_extraPrimes,
      List.mem_filter, decide_eq_true_eq] at old extra
    exact (not_lt_of_ge old.2) extra.2
  have allLoss := loss_summable.sum_le_tsum (centralMertens_basePrimes.toFinset ∪ centralMertens_extraPrimes.toFinset)
    (fun prime _ => (loss_bounds prime).1)
  rw [sum_union separate] at allLoss
  have baseRounded : (315679077639 : ℝ) ≤ ∑ prime ∈ centralMertens_basePrimes.toFinset,
      (centralMertens_baseUnit prime : ℝ) := by
    rw [← Nat.cast_sum, List.sum_toFinset _ baseNodup]
    exact_mod_cast centralMertens_baseUnits_lower
  have original : (315679077639 : ℝ) / 10^12 ≤ ∑ prime ∈ centralMertens_basePrimes.toFinset,
      primeLoss prime := by
    refine (div_le_div_of_nonneg_right baseRounded (by norm_num)).trans ?_
    rw [sum_div]
    exact sum_le_sum (fun prime member => centralMertens_baseUnit_le prime
      (centralMertens_notePrimes_prime (List.mem_filter.mp (List.mem_toFinset.mp member)).1))
  have extraRounded : (27000000000 : ℝ) ≤ ∑ prime ∈ centralMertens_extraPrimes.toFinset,
      (centralMertens_extraUnit prime : ℝ) := by
    rw [← Nat.cast_sum, List.sum_toFinset _ extraNodup]
    exact_mod_cast centralMertens_extraUnits_lower
  have extra : (27000000000 : ℝ) / 10^15 ≤ ∑ prime ∈ centralMertens_extraPrimes.toFinset,
      primeLoss prime := by
    refine (div_le_div_of_nonneg_right extraRounded (by norm_num)).trans ?_
    rw [sum_div]
    exact sum_le_sum (fun prime member => centralMertens_extraUnit_le prime
      (centralMertens_notePrimes_prime (List.mem_filter.mp (List.mem_toFinset.mp member)).1))
  have summand : (fun prime : ℕ => if prime.Prime then log (1 - 1 / (prime : ℝ)) +
      1 / (prime : ℝ) else 0) = fun prime => -primeLoss prime := by
    funext prime
    by_cases hp : prime.Prime <;> simp [primeLoss, hp] <;> ring
  rw [meisselMertensConstant, summand, tsum_neg]
  norm_num at original extra
  linarith only [original, extra, allLoss, ChenSections.EulerGamma.gamma_bounds.2]

#print axioms centralMertensConstant_le

end
end UnifiedSievePilot
