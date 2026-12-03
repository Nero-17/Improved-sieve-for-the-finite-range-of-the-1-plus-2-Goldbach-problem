import SwitchedPilotCompensation

namespace UnifiedSievePilot

open Finset Real
open scoped Classical BigOperators

noncomputable section

private def pilotLeftSelbergIndices : Finset (Finset ℕ) :=
  ([∅, {11}, {13}, {17}, {19}, {23}, {29}, {31}, {37}, {41},
    {43}, {47}, {53}, {59}, {61}, {67}, {71}, {73}, {79}, {83},
    {89}, {97}, {101}, {103}, {107}, {109}, {113}, {127}, {131}, {137},
    {139}, {149}, {151}, {157}, {163}, {167}, {173}, {179}, {181}, {191},
    {193}, {197}, {199}, {211}, {223}, {227}, {229}, {233}, {239}, {241},
    {251}, {257}, {263}, {269}, {271}, {277}, {281}, {283}, {293}, {307},
    {311}, {313}, {317}, {331}, {337}, {347}, {349}, {353}, {359}, {367},
    {373}, {379}, {383}, {389}, {397}, {401}, {409}, {419}, {421}, {431},
    {433}, {439}, {443}, {449}, {457}, {461}, {463}, {467}, {479}, {487},
    {491}, {499}, {503}, {509}, {521}, {523}, {541}, {547}, {557}, {563},
    {569}, {571}, {577}, {587}, {593}, {599}, {601}, {607}, {613}, {617},
    {619}, {631}, {641}, {643}, {647}, {653}, {659}, {661}, {673}, {677},
    {683}, {11, 13}, {11, 17}, {11, 19}, {11, 23}, {11, 29}, {11, 31}, {11, 37}, {11, 41}, {11, 43},
    {11, 47}, {11, 53}, {11, 59}, {11, 61}, {13, 17}, {13, 19}, {13, 23}, {13, 29}, {13, 31}, {13, 37},
    {13, 41}, {13, 43}, {13, 47}, {13, 53}, {17, 19}, {17, 23}, {17, 29}, {17, 31}, {17, 37}, {19, 23},
    {19, 29}, {19, 31}, {23, 29}] : List (Finset ℕ)).toFinset

private def switchedDivisorWeightRat (factors : Finset ℕ) : ℚ :=
  ∏ p ∈ factors, 1 / ((p : ℚ) - 2)

private theorem switchedDivisorWeightRat_cast (factors : Finset ℕ) :
    (switchedDivisorWeightRat factors : ℝ) = switchedDivisorWeight factors := by
  unfold switchedDivisorWeightRat switchedDivisorWeight
  push_cast <;> rfl

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem pilotLeftSelbergIndices_checked :
    ∀ factors ∈ pilotLeftSelbergIndices,
      factors ⊆ switchedEligiblePrimes 689 ∧ (∏ p ∈ factors, p) ≤ 689 := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem pilotLeftSelbergMass_checked :
    (2.14905 : ℚ) < ∑ factors ∈ pilotLeftSelbergIndices, switchedDivisorWeightRat factors := by
  decide +kernel

/-- A directed lower bound for the actual all-prime divisor mass, using only
valid squarefree indices below 689. The unused indices have nonnegative weight. -/
theorem switchedPilot_divisorMass_lower {radius : ℕ} (radiusLower : 689 ≤ radius) :
    2.14905 < switchedDivisorMass (switchedEligiblePrimes radius) radius := by
  have admissible : pilotLeftSelbergIndices ⊆
      switchedDivisorIndices (switchedEligiblePrimes radius) radius := by
    intro factors member
    obtain ⟨eligible, productBound⟩ := pilotLeftSelbergIndices_checked factors member
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, productBound.trans radiusLower⟩
    intro p pMember
    have ⟨lower, upper, prime⟩ := switchedEligiblePrimes_spec (eligible pMember)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lower, upper.trans radiusLower⟩, prime⟩
  have nonnegative (factors : Finset ℕ) (member : factors ∈
      switchedDivisorIndices (switchedEligiblePrimes radius) radius) : 0 ≤ switchedDivisorWeight factors := by
    unfold switchedDivisorWeight
    apply prod_nonneg
    intro p inFactors
    have large := (switchedEligiblePrimes_spec
      ((mem_powerset.mp (mem_filter.mp member).1) inFactors)).1
    have castLarge : (11 : ℝ) ≤ p := by exact_mod_cast large
    have denominator : 0 ≤ (p : ℝ) - 2 := by linarith
    exact div_nonneg zero_le_one denominator
  have computed := (Rat.cast_lt (K := ℝ)).mpr pilotLeftSelbergMass_checked
  rw [Rat.cast_sum] at computed
  simp only [switchedDivisorWeightRat_cast] at computed
  norm_num at computed ⊢
  unfold switchedDivisorMass
  exact computed.trans_le (Finset.sum_le_sum_of_subset_of_nonneg admissible
    (fun factors member _ => nonnegative factors member))

#print axioms switchedPilot_divisorMass_lower

end
end UnifiedSievePilot
