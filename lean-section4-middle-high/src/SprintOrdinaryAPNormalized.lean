import SprintOrdinaryAPRosser
import SprintTailBase

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

/-- The physical Rosser principal divided by the true tail sieve product. -/
def ordinaryAPRosserNormalized (N : ℕ) (coordinates : Finset ℕ)
    (parity : OrdinaryParity) (level : ℝ) : ℝ :=
  let primes := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊
  ordinaryAPRosserMass N coordinates parity level /
    sieveProduct (ordinaryLocalDensity N) (primes.sort (· ≥ ·))

theorem ordinaryAPRosserNormalized_scale {N mark : ℕ}
    (headBelow : (7 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)))
    (coordinates : Finset ℕ) (parity : OrdinaryParity) (level : ℝ) :
    ordinaryAPDensity N mark * ordinaryAPRosserNormalized N coordinates parity level * sieveScale N =
      ((N : ℝ) / 6) * ordinaryHeadVolume N * ordinaryAPDensity N mark *
        ordinaryAPRosserMass N coordinates parity level := by
  let primes := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊
  have positive : 0 < sieveProduct (ordinaryLocalDensity N) (primes.sort (· ≥ ·)) := by
    apply sieveProduct_pos
    intro p _
    unfold ordinaryLocalDensity
    split
    · rename_i active
      have above : (2 : ℝ) < p := by exact_mod_cast active.1
      unfold rootPrimeDensity
      exact (div_lt_one (by linarith)).mpr (by linarith)
    · norm_num
  unfold ordinaryAPRosserNormalized
  rw [ordinaryScale_head_mul_tail headBelow, ← ordinarySieveProduct_sort]
  let volume := sieveProduct (ordinaryLocalDensity N) (primes.sort (· ≥ ·))
  let mass := ordinaryAPRosserMass N coordinates parity level
  change ordinaryAPDensity N mark * (mass / volume) * (((N : ℝ) / 6) * ordinaryHeadVolume N * volume) = _
  calc
    _ = ((N : ℝ) / 6) * ordinaryHeadVolume N * ordinaryAPDensity N mark * ((mass / volume) * volume) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ positive.ne']

theorem ordinaryPrunedRosserProgressionForm_eq_normalized_APError {N mark : ℕ}
    (even : Even N) (positive : 0 < log (N : ℝ))
    (headBelow : (7 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)))
    (markPosition : mark = 1 ∨ mark.Prime ∧ exp ((3 / 32) * log (N : ℝ)) < (mark : ℝ))
    (bases coordinates : Finset ℕ) (parity : OrdinaryParity) (level : ℝ) :
    ordinaryPrunedRosserProgressionForm N mark bases coordinates parity level =
      ordinaryAPDensity N mark * ordinaryAPRosserNormalized N coordinates parity level * sieveScale N +
        ordinaryRosserAPError N mark bases coordinates parity level := by
  rw [ordinaryAPRosserNormalized_scale headBelow,
    ordinaryPrunedRosserProgressionForm_eq_principal_APError even positive headBelow markPosition]

/-- The actual unmarked column lower bound, keeping its signed
AP distribution remainder. -/
theorem ordinaryPrunedSievedColumn_root_principal_lower {N : ℕ} (even : Even N)
    (positive : 0 < log (N : ℝ)) (headBelow : (7 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)))
    (bases coordinates : Finset ℕ) :
    let level := ordinaryUnmarkedLevel (log (N : ℝ))
    ordinaryAPRosserNormalized N coordinates .lower level * sieveScale N +
        ordinaryRosserAPError N 1 bases coordinates .lower level ≤
      ordinaryPrunedSievedColumn N 1 bases := by
  intro level
  have lower := (ordinaryPrunedSievedColumn_rosser_bounds positive headBelow 1 bases coordinates level).1
  rw [ordinaryPrunedRosserProgressionForm_eq_normalized_APError even positive headBelow (Or.inl rfl),
    ordinaryAPDensity_one, one_mul] at lower
  exact lower

/-- The actual marked column upper bound, with its own local density and
signed AP remainder. In particular the principal vanishes if the mark divides N. -/
theorem ordinaryPrunedSievedColumn_mark_principal_upper {N mark : ℕ} (even : Even N)
    (positive : 0 < log (N : ℝ)) (headBelow : (7 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)))
    (prime : mark.Prime) (above : exp ((3 / 32) * log (N : ℝ)) < (mark : ℝ))
    (bases coordinates : Finset ℕ) :
    let level := ordinaryMarkedLevel (log (N : ℝ)) mark
    ordinaryPrunedSievedColumn N mark bases ≤
      ordinaryLocalDensity N mark * ordinaryAPRosserNormalized N coordinates .upper level * sieveScale N +
        ordinaryRosserAPError N mark bases coordinates .upper level := by
  intro level
  have upper := (ordinaryPrunedSievedColumn_rosser_bounds positive headBelow mark bases coordinates level).2
  have markLarge : (7 : ℝ) < (mark : ℝ) := headBelow.trans_lt above
  have markOdd : 2 < mark := by
    have head : (7 : ℕ) < mark := by exact_mod_cast markLarge
    omega
  rw [ordinaryPrunedRosserProgressionForm_eq_normalized_APError even positive headBelow (Or.inr ⟨prime, above⟩),
    ordinaryAPDensity_prime N prime markOdd] at upper
  exact upper

/-- The tail's actual low Rosser checkpoint equals the normalized
principal net and its exact separate root and marked AP distribution terms. -/
theorem sprintTailOrdinaryLowNet_eq_AP_principal {N : ℕ} (even : Even N)
    (positive : 0 < log (N : ℝ)) (headBelow : (7 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)))
    (bases coordinates : Finset ℕ) :
    let rootLevel := ordinaryUnmarkedLevel (log (N : ℝ))
    let markLevel := ordinaryMarkedLevel (log (N : ℝ))
    let lowMarks := ordinaryPrunedLowMarkIndices N
    sprintTailOrdinaryLowNet N bases coordinates =
      (ordinaryAPRosserNormalized N coordinates .lower rootLevel -
        (∑ mark ∈ lowMarks, ordinaryLocalDensity N mark *
          ordinaryAPRosserNormalized N coordinates .upper (markLevel mark)) / 2) * sieveScale N +
      (ordinaryRosserAPError N 1 bases coordinates .lower rootLevel -
        (∑ mark ∈ lowMarks, ordinaryRosserAPError N mark bases coordinates .upper (markLevel mark)) / 2) := by
  intro rootLevel markLevel lowMarks
  unfold sprintTailOrdinaryLowNet ordinaryPrunedLowRosserPayment
  rw [ordinaryPrunedRosserProgressionForm_eq_normalized_APError even positive headBelow (Or.inl rfl),
    ordinaryAPDensity_one, one_mul]
  have markedEquality :
      (∑ mark ∈ lowMarks, ordinaryPrunedRosserProgressionForm N mark bases coordinates .upper (markLevel mark)) =
        ∑ mark ∈ lowMarks,
          (ordinaryLocalDensity N mark * ordinaryAPRosserNormalized N coordinates .upper (markLevel mark) *
            sieveScale N + ordinaryRosserAPError N mark bases coordinates .upper (markLevel mark)) := by
    apply sum_congr rfl
    intro mark member
    obtain ⟨source, _⟩ := mem_filter.mp member
    obtain ⟨_, prime, above, _⟩ := mem_filter.mp source
    have markLarge : (7 : ℝ) < (mark : ℝ) := headBelow.trans_lt above
    have markOdd : 2 < mark := by
      have head : (7 : ℕ) < mark := by exact_mod_cast markLarge
      omega
    rw [ordinaryPrunedRosserProgressionForm_eq_normalized_APError even positive headBelow (Or.inr ⟨prime, above⟩),
      ordinaryAPDensity_prime N prime markOdd]
  change _ - (∑ mark ∈ lowMarks, ordinaryPrunedRosserProgressionForm N mark bases coordinates .upper (markLevel mark)) / 2 = _
  rw [markedEquality, sum_add_distrib, ← sum_mul]
  ring

#print axioms ordinaryPrunedSievedColumn_root_principal_lower
#print axioms ordinaryPrunedSievedColumn_mark_principal_upper
#print axioms sprintTailOrdinaryLowNet_eq_AP_principal

end

end UnifiedSievePilot
