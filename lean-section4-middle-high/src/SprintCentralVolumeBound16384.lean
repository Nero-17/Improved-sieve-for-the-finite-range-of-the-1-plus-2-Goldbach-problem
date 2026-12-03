import SprintCentralVolumeTicks
import SprintTailPrimeCount

namespace UnifiedSievePilot

open Finset Real

private theorem centralVolumeAnchorCovered :
    16384 * 16384 ≤ PsiFinite.baseCover := by decide +kernel

private def centralVolumeAnchorPrimes : List ℕ := 2 :: centralVolumePrimePrefix 16384

private theorem centralVolumeAnchorPrimes_nodup : centralVolumeAnchorPrimes.Nodup := by
  unfold centralVolumeAnchorPrimes
  apply List.nodup_cons.mpr
  exact ⟨fun member => (Nat.lt_irrefl 2)
    ((centralVolumePrimePrefix_mem centralVolumeAnchorCovered).mp member).2.1,
    centralVolumePrimePrefix_nodup _⟩

private theorem centralVolumeAnchorPrimes_set :
    centralVolumeAnchorPrimes.toFinset = (Icc 0 16384).filter Nat.Prime := by
  ext prime
  simp only [centralVolumeAnchorPrimes, List.mem_toFinset, List.mem_cons, mem_filter, mem_Icc,
    Nat.zero_le, true_and, centralVolumePrimePrefix_mem centralVolumeAnchorCovered]
  constructor
  · rintro (rfl | ⟨primality, _, upper⟩)
    · exact ⟨by decide, Nat.prime_two⟩
    · exact ⟨upper, primality⟩
  · rintro ⟨upper, primality⟩
    rcases primality.eq_two_or_odd with two | odd
    · exact Or.inl two
    · have atLeastTwo := primality.two_le
      exact Or.inr ⟨primality, by omega, upper⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1500000 in
/-- Prime-product bound at the analytic anchor, certified from the base bits. -/
theorem sprintCentralVolumeAnchor_theta_logTwo :
    (23451 : ℝ) * log 2 ≤ Chebyshev.theta 16384 := by
  have check : (2 : ℕ)^23451 ≤ centralVolumeAnchorPrimes.prod := by decide +kernel
  let primes := (Icc (0 : ℕ) 16384).filter Nat.Prime
  have product : (2 : ℕ)^23451 ≤ ∏ prime ∈ primes, prime := by
    rw [show primes = centralVolumeAnchorPrimes.toFinset from centralVolumeAnchorPrimes_set.symm,
      List.prod_toFinset _ centralVolumeAnchorPrimes_nodup]
    change (2 : ℕ)^23451 ≤ (centralVolumeAnchorPrimes.map id).prod
    rwa [List.map_id]
  have realProduct : (2 : ℝ)^23451 ≤ ∏ prime ∈ primes, (prime : ℝ) := by
    have casted : ((((2 : ℕ)^23451 : ℕ) : ℝ)) ≤ ((∏ prime ∈ primes, prime : ℕ) : ℝ) :=
      Nat.cast_le.mpr product
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod] using casted
  have logarithm := log_le_log (by positivity : (0 : ℝ) < 2^23451) realProduct
  rw [log_pow, Real.log_prod (fun prime member => by
    exact_mod_cast (mem_filter.mp member).2.ne_zero)] at logarithm
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_ofNat]
  simpa only [Nat.cast_ofNat] using logarithm

theorem sprintCentralVolumeAnchor_theta : (16254 : ℝ) ≤ Chebyshev.theta 16384 := by
  have lower : (0.69314 : ℝ) ≤ log 2 := by
    have rational : (0.69314 : ℚ) ≤ (ordinaryRationalLog 2 1 16).1 := by decide +kernel
    have casted := (Rat.cast_le (K := ℝ)).mpr rational
    exact_mod_cast casted.trans (ordinaryRationalLog_sound (input := 2) (scale := 1) (by decide) 16).1
  exact (by linarith only [lower] : (16254 : ℝ) ≤ 23451 * log 2).trans
    sprintCentralVolumeAnchor_theta_logTwo

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1500000 in
/-- The actual endpoint product pays for the global analytic tail. -/
theorem sprintCentralVolumeAnchor_product :
    (0.74062 : ℝ) ≤ ordinaryPrimeVolumeBefore 16384 * log 16384 := by
  have productCheck : centralVolumeClosedTicks 16384 = 76321120970275863 := by rfl
  have product := centralVolumeClosedTicks_le centralVolumeAnchorCovered
  rw [productCheck] at product
  have logarithm := (ordinaryRationalLog_sound (input := 16384) (scale := 14) (by decide) 16).1
  have certificate : (0.74062 : ℚ) ≤ ((76321120970275863 : ℚ) / centralVolumeTickScale) *
      (ordinaryRationalLog 16384 14 16).1 := by decide +kernel
  have casted := (Rat.cast_le (K := ℝ)).mpr certificate
  push_cast at casted
  have logNonnegative : (0 : ℚ) ≤ (ordinaryRationalLog 16384 14 16).1 := by decide +kernel
  have logReal : 0 ≤ ((ordinaryRationalLog 16384 14 16).1 : ℝ) := Rat.cast_nonneg.mpr logNonnegative
  exact casted.trans (mul_le_mul product logarithm logReal (ordinaryPrimeVolumeBefore_pos _).le)

#print axioms sprintCentralVolumeAnchor_theta
#print axioms sprintCentralVolumeAnchor_product

end UnifiedSievePilot
