import OrdinaryVirtualRosserAverage
import OrdinaryNormalization

namespace UnifiedSievePilot

open Finset Real
open scoped BigOperators Classical

noncomputable section

def ordinaryPilotFullEligible (number : ℕ) : Finset ℕ :=
  ordinarySpectrumHead ∪ ordinaryPilotTail number

def ordinaryPilotVirtualActive (number : ℕ) : Finset ℕ :=
  (ordinaryPilotFullEligible number).filter (fun p => ¬p ∣ number)

def ordinaryPilotMissingSurvival (number : ℕ) : ℝ :=
  ∏ p ∈ (ordinaryPilotFullEligible number).filter (fun p => p ∣ number), (1 - rootPrimeDensity p)

theorem ordinaryPilotEligible_prime {number prime : ℕ} (member : prime ∈ ordinaryPilotFullEligible number) :
    prime.Prime ∧ 2 < prime := by
  rcases mem_union.mp member with head | tail
  · exact ⟨(ordinaryPilotHead_prime head).1, (ordinaryPilotHead_prime head).2.1⟩
  · exact ⟨(ordinaryPilotTail_prime tail).2, (show 2 < 7 by decide).trans (ordinaryPilotTail_prime tail).1⟩

theorem ordinaryPilotVirtualActive_eq_sieve {number : ℕ} (positive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ log (number : ℝ)) (right : log (number : ℝ) ≤ 4667 / 100) :
    ordinaryPilotVirtualActive number = sievePrimes number := by
  let cutoff := exp ((3 / 32 : ℝ) * log (number : ℝ))
  have floorHead : 7 ≤ ⌊cutoff⌋₊ := (Nat.le_floor_iff (exp_pos _).le).mpr
    ((show (7 : ℝ) ≤ 77 by norm_num).trans (ordinaryPilot_primeCutoff left right).1)
  have tailEq := ordinaryPilotTail_eq_physical positive left right
  ext p
  simp only [ordinaryPilotVirtualActive, ordinaryPilotFullEligible, tailEq, sievePrimes, ordinaryPrimePrefix,
    Finset.mem_filter, Finset.mem_union, Finset.mem_range]
  constructor
  · rintro ⟨head | ⟨range, large, prime⟩, active⟩
    · obtain ⟨prime, large, bounded⟩ := ordinaryPilotHead_prime head
      exact ⟨Nat.lt_succ_of_le (bounded.trans floorHead), prime, large, active⟩
    · exact ⟨range, prime, by omega, active⟩
  · rintro ⟨range, prime, large, active⟩
    refine ⟨?_, active⟩
    by_cases head : p ≤ 7
    · have sameHead : ordinarySpectrumHead = ordinaryHeadPrimes := rfl
      rw [sameHead]
      exact Or.inl ((mem_ordinaryHeadPrimes_iff p).mpr ⟨large, head, prime⟩)
    · exact Or.inr ⟨range, by omega, prime⟩

theorem ordinaryPilotMissingSurvival_pos (number : ℕ) : 0 < ordinaryPilotMissingSurvival number := by
  unfold ordinaryPilotMissingSurvival
  apply prod_pos
  intro p member
  have primeLarge : (2 : ℝ) < p := by exact_mod_cast (ordinaryPilotEligible_prime (mem_filter.mp member).1).2
  unfold rootPrimeDensity
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

theorem ordinaryPilotRootPrimeProduct_pos (cap : ℕ) : 0 < rootPrimeProduct (rootPrimes cap) := by
  unfold rootPrimeProduct
  apply List.prod_pos
  intro factor member
  obtain ⟨p, occurs, rfl⟩ := List.mem_map.mp member
  have large : 7 < p ∧ p.Prime := by simpa [rootPrimes] using (List.mem_filter.mp occurs).2
  omega

theorem ordinaryPilotTailVolume_eq (number : ℕ) :
    let cap := ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * log (number : ℝ)))
    (∏ p ∈ ordinaryPilotTail number, (1 - rootPrimeDensity p)) =
      (rootVolumeNumerator (rootPrimes cap) : ℝ) / rootPrimeProduct (rootPrimes cap) := by
  dsimp only
  let cap := ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * log (number : ℝ)))
  have distinct : (rootPrimes cap).reverse.Nodup := by
    rw [List.nodup_reverse]
    exact List.Nodup.filter _ List.nodup_range
  have copied : ((rootPrimes cap).reverse).toFinset = ordinaryPilotTail number := by
    ext p
    simp [ordinaryPilotTail, cap]
  have product (primes : List ℕ) :
      sieveProduct rootPrimeDensity primes =
        (primes.map fun p => 1 - rootPrimeDensity p).prod := by
    induction primes with
    | nil => rfl
    | cons p ps ih => simp [sieveProduct, ih]
  rw [← copied, List.prod_toFinset _ distinct, ← product]
  exact (eq_div_iff (Nat.cast_ne_zero.mpr (ordinaryPilotRootPrimeProduct_pos cap).ne')).mpr
    (rootTailEuler_mul_rootPrimeProduct cap)

theorem ordinaryPilotFullHeadVolume :
    (∏ p ∈ ordinarySpectrumHead, (1 - rootPrimeDensity p)) = (5 / 16 : ℝ) := by
  norm_num [ordinarySpectrumHead, rootPrimeDensity, Finset.prod_insert]

theorem ordinaryPilotMissingSet_eq_sdiff {number : ℕ} (positive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ log (number : ℝ)) (right : log (number : ℝ) ≤ 4667 / 100) :
    (ordinaryPilotFullEligible number).filter (fun p => p ∣ number) =
      ordinaryPilotFullEligible number \ sievePrimes number := by
  rw [← ordinaryPilotVirtualActive_eq_sieve positive left right]
  ext p
  simp only [ordinaryPilotVirtualActive, mem_filter, mem_sdiff]
  tauto

theorem ordinaryPilotVirtualNormalizedScale_product {number : ℕ} (positive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ log (number : ℝ)) (right : log (number : ℝ) ≤ 4667 / 100) :
    sieveScale number * ordinaryPilotMissingSurvival number =
      ((number : ℝ) / 6) * ∏ p ∈ ordinaryPilotFullEligible number, (1 - rootPrimeDensity p) := by
  have combined :
      (∏ p ∈ ordinaryPilotVirtualActive number, (1 - rootPrimeDensity p)) *
        ordinaryPilotMissingSurvival number =
      ∏ p ∈ ordinaryPilotFullEligible number, (1 - rootPrimeDensity p) := by
    simpa only [ordinaryPilotVirtualActive, ordinaryPilotMissingSurvival, not_not] using
      (Finset.prod_filter_mul_prod_filter_not (ordinaryPilotFullEligible number)
        (fun p => ¬p ∣ number) (fun p => 1 - rootPrimeDensity p))
  unfold sieveScale
  rw [← ordinaryPilotVirtualActive_eq_sieve positive left right]
  change ((number : ℝ) / 6) * (∏ p ∈ ordinaryPilotVirtualActive number, (1 - rootPrimeDensity p)) *
    ordinaryPilotMissingSurvival number = _
  rw [mul_assoc, combined]

theorem ordinaryPilotVirtualNormalizedScale {number : ℕ} (positive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ log (number : ℝ)) (right : log (number : ℝ) ≤ 4667 / 100) :
    let cap := ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * log (number : ℝ)))
    sieveScale number * ordinaryPilotMissingSurvival number =
      ((number : ℝ) / 6) * ((5 / 16 : ℝ) *
        ((rootVolumeNumerator (rootPrimes cap) : ℝ) / (rootPrimeProduct (rootPrimes cap) : ℝ))) := by
  dsimp only
  have disjoint : Disjoint ordinarySpectrumHead (ordinaryPilotTail number) := by
    rw [Finset.disjoint_left]
    intro p head tail
    exact (not_lt_of_ge (ordinaryPilotHead_prime head).2.2) (ordinaryPilotTail_prime tail).1
  rw [ordinaryPilotVirtualNormalizedScale_product positive left right, ordinaryPilotFullEligible, Finset.prod_union disjoint,
    ordinaryPilotFullHeadVolume, ordinaryPilotTailVolume_eq]

#print axioms ordinaryPilotVirtualActive_eq_sieve
#print axioms ordinaryPilotVirtualNormalizedScale_product
#print axioms ordinaryPilotVirtualNormalizedScale

end
end UnifiedSievePilot
