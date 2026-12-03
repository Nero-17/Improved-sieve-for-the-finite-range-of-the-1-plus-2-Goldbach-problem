import SprintCentralOrdinaryLastPrimeMass

namespace UnifiedSievePilot

open Finset

def centralEarlyFrozenPrimes : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
    179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

theorem centralEarlyFrozenPrimes_nodup : centralEarlyFrozenPrimes.Nodup := by decide

theorem centralEarlyFrozenPrimes_eq : centralEarlyFrozenPrimes.toFinset = tailLastPrimeFinite := by
  decide +kernel

theorem centralEarlyFrozenPrimes_sum (weight : ℕ → ℝ) :
    (centralEarlyFrozenPrimes.map weight).sum = ∑ r ∈ tailLastPrimeFinite, weight r := by
  rw [← centralEarlyFrozenPrimes_eq, List.sum_toFinset _ centralEarlyFrozenPrimes_nodup]

#print axioms centralEarlyFrozenPrimes_eq

end UnifiedSievePilot
