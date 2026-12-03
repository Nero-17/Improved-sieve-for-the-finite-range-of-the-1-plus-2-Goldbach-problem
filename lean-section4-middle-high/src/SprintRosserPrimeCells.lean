import SprintRosserVolume
import SprintRosserCells
import RosserMissingPrimes
import OrdinaryVirtualRosserBounds
import ChenSections.UpperLabels

namespace UnifiedSievePilot

open Finset
open ChenSections.UpperLabels

noncomputable section

def rosserPrimeByRank : List ℕ → ℕ → ℕ
  | [], _ => 3
  | prime :: _, 0 => prime
  | _ :: primes, index + 1 => rosserPrimeByRank primes index

def rosserDensityByRank (primes : List ℕ) (index : ℕ) : ℝ :=
  1 / ((rosserPrimeByRank primes index : ℝ) - 1)

theorem rosserPrimeByRank_mem (primes : List ℕ) (index : ℕ) (inRange : index < primes.length) :
    rosserPrimeByRank primes index ∈ primes := by
  induction primes generalizing index with
  | nil => simp at inRange
  | cons prime primes ih =>
    cases index with
    | zero => simp [rosserPrimeByRank]
    | succ index =>
      exact List.mem_cons_of_mem prime (ih index (by simpa using inRange))

theorem rosserDensityByRank_bounded (primes : List ℕ) (odd : ∀ prime ∈ primes, 2 < prime)
    (index : ℕ) : 0 < rosserDensityByRank primes index ∧ rosserDensityByRank primes index < 1 := by
  have oddOrPadding : 2 < rosserPrimeByRank primes index := by
    induction primes generalizing index with
    | nil => change 2 < 3; decide
    | cons prime primes ih =>
      cases index with
      | zero => exact odd prime (by simp)
      | succ index => exact ih (fun p member => odd p (List.mem_cons_of_mem _ member)) index
  have lower : (2 : ℝ) < rosserPrimeByRank primes index := by exact_mod_cast oddOrPadding
  have denom : (0 : ℝ) < (rosserPrimeByRank primes index : ℝ) - 1 := by linarith
  exact ⟨one_div_pos.mpr denom, (div_lt_one denom).mpr (by linarith)⟩

private theorem endpoint_shift (density : ℕ → ℝ) (index : ℕ) :
    endpoint density (index + 1) = (1 - density 0) * endpoint (fun i => density (i + 1)) index := by
  induction index with
  | zero => simp [endpoint]
  | succ index ih =>
    change endpoint density (index + 1) * (1 - density (index + 1)) =
      (1 - density 0) * (endpoint (fun i => density (i + 1)) index * (1 - density (index + 1)))
    rw [ih, mul_assoc]

/-- In descending prime order the recursion's endpoint is the exact partial
Euler product through the selected prime, including the head factor's cancellation. -/
theorem endpoint_eq_rosserTail_product (primes : List ℕ) (index : ℕ) (inRange : index ≤ primes.length) :
    endpoint (rosserDensityByRank primes) index =
      sieveProduct (fun prime : ℕ => 1 / ((prime : ℝ) - 1)) (primes.take index) := by
  induction primes generalizing index with
  | nil =>
    have zeroIndex : index = 0 := by simpa using inRange
    subst index
    rfl
  | cons prime primes ih =>
    cases index with
    | zero => rfl
    | succ index =>
      rw [endpoint_shift]
      have shift : (fun i => rosserDensityByRank (prime :: primes) (i + 1)) = rosserDensityByRank primes := rfl
      rw [shift, ih index (by simpa using inRange)]
      rfl

private theorem rosserTail_filter_below_rank (primes : List ℕ) (index : ℕ)
    (ordered : primes.Pairwise (· > ·)) (inRange : index < primes.length) :
    primes.filter (fun prime => decide (prime < rosserPrimeByRank primes index)) = primes.drop (index + 1) := by
  induction primes generalizing index with
  | nil => simp at inRange
  | cons prime primes ih =>
    obtain ⟨headGreater, childOrdered⟩ := List.pairwise_cons.mp ordered
    cases index with
    | zero =>
      simp only [rosserPrimeByRank, List.filter_cons, lt_self_iff_false, decide_false,
        Bool.false_eq_true, ite_false, List.drop_succ_cons, List.drop_zero]
      exact List.filter_eq_self.mpr (fun p member => decide_eq_true (headGreater p member))
    | succ index =>
      have smallerIndex : index < primes.length := by simpa using inRange
      have rankBelow : rosserPrimeByRank primes index < prime :=
        headGreater _ (rosserPrimeByRank_mem primes index smallerIndex)
      simp only [rosserPrimeByRank, List.filter_cons, not_lt_of_ge rankBelow.le,
        decide_false, Bool.false_eq_true, ite_false, List.drop_succ_cons]
      exact ih index childOrdered smallerIndex

private theorem sieveProduct_append {α : Type*} (density : α → ℝ) (first second : List α) :
    sieveProduct density (first ++ second) = sieveProduct density first * sieveProduct density second := by
  induction first with
  | nil => simp [sieveProduct]
  | cons x xs ih => simp [sieveProduct, ih, mul_assoc]

/-- Matching rank-based density to the actual Euler product at a physical
prime. This is the cancellation at the final failed test. -/
theorem endpoint_eq_full_div_unused (primes : List ℕ) (index : ℕ)
    (odd : ∀ prime ∈ primes, 2 < prime) (ordered : primes.Pairwise (· > ·)) (inRange : index < primes.length) :
    let density (prime : ℕ) : ℝ := 1 / ((prime : ℝ) - 1)
    endpoint (rosserDensityByRank primes) (index + 1) =
      sieveProduct density primes /
        sieveProduct density (primes.filter (fun prime => decide (prime < rosserPrimeByRank primes index))) := by
  intro density
  rw [rosserTail_filter_below_rank primes index ordered inRange,
    endpoint_eq_rosserTail_product primes (index + 1) (Nat.succ_le_iff.mpr inRange)]
  have positive : 0 < sieveProduct density (primes.drop (index + 1)) := by
    apply sieveProduct_pos
    intro prime member
    have primeAbove : (2 : ℝ) < prime := by exact_mod_cast odd prime (List.mem_of_mem_drop member)
    exact (div_lt_one (by linarith)).mpr (by linarith)
  apply (eq_div_iff positive.ne').mpr
  rw [← sieveProduct_append, List.take_append_drop]

private theorem rosserTailBefore_of_active {cutoff : ℝ} {prime : ℕ}
    (primeActive : prime ∈ ordinaryPrimePrefix ⌊cutoff⌋₊) :
    rosserTailBefore (prime : ℝ) = (ordinaryPrimePrefix ⌊cutoff⌋₊).filter (· < prime) := by
  classical
  have coverage : prime < ⌊cutoff⌋₊ + 1 := Finset.mem_range.mp (Finset.mem_filter.mp primeActive).1
  ext p
  simp only [rosserTailBefore, ordinaryPrimePrefix, Nat.ceil_natCast, Finset.mem_filter, Finset.mem_range,
    Nat.cast_lt]
  constructor
  · rintro ⟨_, above, primality, smaller⟩
    exact ⟨⟨smaller.trans coverage, above, primality⟩, smaller⟩
  · rintro ⟨⟨_, above, primality⟩, smaller⟩
    exact ⟨smaller.trans (Nat.lt_succ_self _), above, primality, smaller⟩

/-- The prime-indexed continuous cell coordinate in the library is exactly
the coordinate used by the actual ordinary sieve at an integer cutoff. -/
theorem ordinaryPhysicalLabel_eq_ranked_rosserCell {number : ℕ} (positive : 0 < number)
    (lengthPositive : 0 < Real.log (number : ℝ)) (sample : ℕ → ℝ) (index : ℕ) :
    let length := Real.log (number : ℝ)
    let cutoff := Real.exp ((3 / 32 : ℝ) * length)
    let primes := (ordinaryPrimePrefix ⌊cutoff⌋₊).sort (· ≥ ·)
    primes.Pairwise (· > ·) → index < primes.length →
    ordinaryPhysicalLabel length sample (rosserPrimeByRank primes index) / ((3 / 32 : ℝ) * length) =
      rosserCellLabel (endpoint (rosserDensityByRank primes) (index + 1))
        (rosserDensityByRank primes index) (sample (rosserPrimeByRank primes index)) := by
  intro length cutoff primes ordered inRange
  let prime := rosserPrimeByRank primes index
  let density (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)
  have primeActive : prime ∈ ordinaryPrimePrefix ⌊cutoff⌋₊ :=
    (Finset.mem_sort _).mp (rosserPrimeByRank_mem primes index inRange)
  have primeLarge : 7 < prime := (Finset.mem_filter.mp primeActive).2.1
  have primeLargeReal : (7 : ℝ) < prime := by exact_mod_cast primeLarge
  have cutoffLarge : (7 : ℝ) < cutoff := primeLargeReal.trans_le
    ((Nat.le_floor_iff (Real.exp_pos _).le).mp
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp primeActive).1)))
  have inputAboveTwo (p : ℕ) (present : p ∈ primes) : 2 < p :=
    (by decide : (2 : ℕ) < 7).trans ((Finset.mem_filter.mp ((Finset.mem_sort _).mp present)).2.1)
  have filteredList : primes.filter (fun p => decide (p < prime)) =
      ((ordinaryPrimePrefix ⌊cutoff⌋₊).filter (· < prime)).sort (· ≥ ·) := by
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ forward backward => le_antisymm backward forward)
      (List.Pairwise.filter _ (ordered.imp fun h => h.le)) (Finset.pairwise_sort _ _)
    apply List.perm_of_nodup_nodup_toFinset_eq (List.Nodup.filter _ (Finset.sort_nodup _ _))
      (Finset.sort_nodup _ _)
    ext p
    simp [primes, List.mem_filter, Finset.mem_sort]
  have exactPrimeVolume : ordinaryPrimeVolumeBefore prime =
      (5 / 16 : ℝ) * sieveProduct density (primes.filter (fun p => decide (p < prime))) := by
    rw [ordinaryPrimeVolumeBefore_split_head primeLargeReal, rosserTailBefore_of_active primeActive,
      filteredList, ordinarySieveProduct_sort]
  have exactCutoffVolume : ordinaryPrimeVolumeBefore cutoff = (5 / 16 : ℝ) * sieveProduct density primes := by
    rw [ordinaryPrimeVolumeBefore_integer_cutoff positive cutoffLarge, ordinarySieveProduct_sort]
  rw [ordinaryPhysicalLabel_eq_rosserCellLabel lengthPositive sample prime,
    endpoint_eq_full_div_unused primes index inputAboveTwo ordered inRange,
    exactCutoffVolume, exactPrimeVolume]
  have cancelled : ∀ (a b : ℝ), (5 / 16 : ℝ) * a / ((5 / 16 : ℝ) * b) = a / b := by
    intro a b
    by_cases bZero : b = 0
    · simp [bZero]
    · field_simp [bZero]
  rw [cancelled] <;> rfl

#print axioms endpoint_eq_rosserTail_product
#print axioms endpoint_eq_full_div_unused
#print axioms ordinaryPhysicalLabel_eq_ranked_rosserCell

end

end UnifiedSievePilot
