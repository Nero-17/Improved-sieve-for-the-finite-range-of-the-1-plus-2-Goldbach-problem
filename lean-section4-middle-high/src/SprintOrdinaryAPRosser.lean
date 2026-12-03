import SprintOrdinaryAPPrincipal
import SprintRosserAverage
import OrdinaryVirtualRosserBounds

namespace UnifiedSievePilot

open Finset MeasureTheory Real Set
open scoped Classical

noncomputable section

/-- Select the lower or upper physical average with the actual local densities. -/
def ordinaryAPRosserMass (N : ℕ) (coordinates : Finset ℕ)
    (parity : OrdinaryParity) (level : ℝ) : ℝ :=
  let length := log (N : ℝ)
  let primes := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
  let masses := averagedPrincipalRosser coordinates length level (primes.sort (· ≥ ·))
    (ordinaryLocalDensity N)
  match parity with
  | .lower => masses.2
  | .upper => masses.1

theorem ordinaryAPRosserMass_eq_wordSum {N : ℕ} (positive : 0 < log (N : ℝ))
    (coordinates : Finset ℕ) (parity : OrdinaryParity) (level : ℝ) :
    ordinaryAPRosserMass N coordinates parity level =
      ∑ word ∈ ordinaryPhysicalDivisors (log (N : ℝ)),
        ordinaryWordProbability coordinates parity (log (N : ℝ)) level word * ordinaryWordSign word *
          (word.map (ordinaryLocalDensity N)).prod := by
  let length := log (N : ℝ)
  let density := ordinaryLocalDensity N
  let signed (word : List ℕ) := ordinaryWordSign word * (word.map density).prod
  let pointValue (sample : ↥coordinates → ℝ) :=
    ordinaryRosserSum (ordinaryPhysicalDivisors length) (fun word => (word.map density).prod)
      (ordinaryRosserPasses parity
        (fun p => ordinaryPhysicalLabel length (sieveSample coordinates sample) p / length)
        (level / length))
  have average :
      ordinaryAPRosserMass N coordinates parity level =
        ∫ sample, pointValue sample ∂uniformLabelDraws coordinates := by
    have pointwise (sample : ↥coordinates → ℝ) :=
      ordinaryRosserMass_eq_physicalWordSum parity (level := level) positive
        (sieveSample coordinates sample) density
    cases parity
    · exact integral_congr_ae (ae_of_all _ fun sample => pointwise sample)
    · exact integral_congr_ae (ae_of_all _ fun sample => pointwise sample)
  rw [average]
  simp_rw [mul_assoc]
  have result :=
    (ordinaryWeightedAcceptance_integral coordinates parity length (level / length)
      (ordinaryPhysicalDivisors length) id signed).2
  convert result using 2
  · funext sample
    unfold pointValue ordinaryRosserSum
    apply sum_congr rfl
    intro word _
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, id_eq, signed, ordinaryWordSign]
    split_ifs <;> ring
  · rfl

private theorem ordinaryAP_wordGeometry {N mark : ℕ} {word : List ℕ}
    (headBelow : (7 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)))
    (markPosition : mark = 1 ∨ mark.Prime ∧ exp ((3 / 32) * log (N : ℝ)) < (mark : ℝ))
    (member : word ∈ ordinaryPhysicalDivisors (log (N : ℝ))) :
    mark.Coprime word.prod ∧
      (mark * word.prod).Coprime (∏ p ∈ ordinaryHeadPrimes, p) ∧
      ordinaryAPDensity N word.prod = (word.map (ordinaryLocalDensity N)).prod := by
  let cutoff := exp ((3 / 32) * log (N : ℝ))
  have sublist := (ordinaryPhysicalDivisors_iff_sublist (log (N : ℝ)) word).mp member
  have nodup := (Finset.sort_nodup (ordinaryPrimePrefix ⌊cutoff⌋₊) (· ≥ ·)).sublist sublist
  have listProd : (∏ p ∈ word.toFinset, p) = word.prod := by
    change word.toFinset.prod id = word.prod
    rw [List.prod_toFinset id nodup]
    simp
  have wordPrime {p : ℕ} (present : p ∈ word.toFinset) :=
    ordinaryPhysicalDivisors_prime member (List.mem_toFinset.mp present)
  have wordBound {p : ℕ} (present : p ∈ word.toFinset) : (p : ℝ) ≤ cutoff := by
    have primePresent := (mem_sort _).mp (sublist.subset (List.mem_toFinset.mp present))
    have below := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp primePresent).1)
    exact (Nat.le_floor_iff (exp_pos _).le).mp below
  have markCoprime : mark.Coprime (∏ p ∈ word.toFinset, p) := by
    rcases markPosition with rfl | ⟨prime, larger⟩
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_prod_right_iff.mpr fun p present =>
        (Nat.coprime_primes prime (wordPrime present).2).mpr
          (fun same => (not_lt_of_ge (wordBound present)) (same ▸ larger))
  have headCoprime : (mark * (∏ p ∈ word.toFinset, p)).Coprime (∏ p ∈ ordinaryHeadPrimes, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p present
    obtain ⟨_, upper, prime⟩ := (mem_ordinaryHeadPrimes_iff p).mp present
    apply Nat.coprime_mul_iff_left.mpr
    refine ⟨?_, (Nat.coprime_prod_right_iff.mpr fun q member =>
      (Nat.coprime_primes prime (wordPrime member).2).mpr (by
        have larger := (wordPrime member).1
        omega)).symm⟩
    rcases markPosition with rfl | ⟨markPrime, markAbove⟩
    · exact Nat.coprime_one_left _
    · refine (Nat.coprime_primes markPrime prime).mpr ?_
      intro same
      have headUpper : (p : ℝ) ≤ 7 := by exact_mod_cast upper
      exact (not_lt_of_ge (headUpper.trans headBelow)) (same ▸ markAbove)
  rw [← listProd]
  exact ⟨markCoprime, headCoprime, (ordinaryAPDensity_prime_product N word.toFinset
    (fun _ present => (wordPrime present).2) (fun _ present => by
      have above := (wordPrime present).1
      omega)).trans (List.prod_toFinset _ nodup)⟩

/-- Signed remainder of the actual root or marked Rosser progression form. -/
def ordinaryRosserAPError (N mark : ℕ) (bases coordinates : Finset ℕ)
    (parity : OrdinaryParity) (level : ℝ) : ℝ :=
  ∑ word ∈ ordinaryPhysicalDivisors (log (N : ℝ)),
    ordinaryWordProbability coordinates parity (log (N : ℝ)) level word * ordinaryWordSign word *
      ordinaryHeadAPError N (mark * word.prod) bases

/-- Exact main term and signed AP remainder for a real pruned Rosser column. -/
theorem ordinaryPrunedRosserProgressionForm_eq_principal_APError {N mark : ℕ}
    (even : Even N) (positive : 0 < log (N : ℝ))
    (headBelow : (7 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)))
    (markPosition : mark = 1 ∨ mark.Prime ∧ exp ((3 / 32) * log (N : ℝ)) < (mark : ℝ))
    (bases coordinates : Finset ℕ) (parity : OrdinaryParity) (level : ℝ) :
    ordinaryPrunedRosserProgressionForm N mark bases coordinates parity level =
      ((N : ℝ) / 6) * ordinaryHeadVolume N * ordinaryAPDensity N mark *
        ordinaryAPRosserMass N coordinates parity level +
        ordinaryRosserAPError N mark bases coordinates parity level := by
  unfold ordinaryPrunedRosserProgressionForm ordinaryRosserAPError
  rw [ordinaryAPRosserMass_eq_wordSum positive, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro word member
  obtain ⟨markCoprime, headCoprime, density⟩ :=
    ordinaryAP_wordGeometry headBelow markPosition member
  rw [ordinaryPrunedHeadColumn_eq_principal_APError even bases markCoprime headCoprime,
    ordinaryAPPrincipal_eq_density, ordinaryAPDensity_mul markCoprime, density]
  ring

#print axioms ordinaryPrunedRosserProgressionForm_eq_principal_APError

end

end UnifiedSievePilot
