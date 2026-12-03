import SwitchedVirtualDecomposition

namespace UnifiedSievePilot

open Finset
open scoped Classical

noncomputable section

def switchedCenteredCoordinate (hits : Finset ℕ) (prime : ℕ) : ℝ :=
  if prime ∈ hits then 2 - (prime : ℝ) else 1

def switchedCenteredMoment (prime exponent : ℕ) : ℝ :=
  switchedVirtualSurvival prime +
    (1 - switchedVirtualSurvival prime) * (2 - (prime : ℝ)) ^ exponent

theorem switchedCenteredMoment_one {prime : ℕ} (large : 2 < prime) :
    switchedCenteredMoment prime 1 = 0 := by
  have above : (2 : ℝ) < prime := by exact_mod_cast large
  unfold switchedCenteredMoment switchedVirtualSurvival
  field_simp [show (prime : ℝ) - 1 ≠ 0 by linarith] <;> ring

theorem switchedCenteredMoment_two {prime : ℕ} (large : 2 < prime) :
    switchedCenteredMoment prime 2 = (prime : ℝ) - 2 := by
  have above : (2 : ℝ) < prime := by exact_mod_cast large
  unfold switchedCenteredMoment switchedVirtualSurvival
  field_simp [show (prime : ℝ) - 1 ≠ 0 by linarith] <;> ring

/-- Independent virtual hits permit a separate exact local moment at each
prime in a product of centered coordinates. -/
theorem switchedVirtualAverage_coordinateProduct (virtual : List ℕ)
    (distinct : virtual.Nodup) (support : Finset ℕ) (exponent : ℕ → ℕ) (hits : Finset ℕ)
    (absent : ∀ p ∈ virtual, p ∉ hits) :
    switchedVirtualAverage virtual
        (fun state => ∏ p ∈ support, switchedCenteredCoordinate state p ^ exponent p) hits =
      ∏ p ∈ support, if p ∈ virtual then switchedCenteredMoment p (exponent p)
        else switchedCenteredCoordinate hits p ^ exponent p := by
  induction virtual generalizing hits with
  | nil => simp [switchedVirtualAverage]
  | cons prime virtual ih =>
    obtain ⟨primeAbsent, tailDistinct⟩ := List.nodup_cons.mp distinct
    have noHit : prime ∉ hits := absent prime (by simp)
    have tailAbsent : ∀ p ∈ virtual, p ∉ hits :=
      fun p member => absent p (List.mem_cons_of_mem _ member)
    have insertAbsent : ∀ p ∈ virtual, p ∉ insert prime hits := by
      intro p member
      have ne : p ≠ prime := by rintro rfl; exact primeAbsent member
      simpa [ne] using tailAbsent p member
    let term (p : ℕ) :=
      if p ∈ virtual then switchedCenteredMoment p (exponent p)
      else switchedCenteredCoordinate hits p ^ exponent p
    have sameRest (p : ℕ) (different : p ≠ prime) :
        (if p ∈ virtual then switchedCenteredMoment p (exponent p)
          else switchedCenteredCoordinate (insert prime hits) p ^ exponent p) = term p := by
      by_cases member : p ∈ virtual
      · simp [term, member]
      · simp [term, member, switchedCenteredCoordinate, different]
    have newRest (p : ℕ) (different : p ≠ prime) :
        (if p ∈ prime :: virtual then switchedCenteredMoment p (exponent p)
          else switchedCenteredCoordinate hits p ^ exponent p) = term p := by
      simp [term, different]
    simp only [switchedVirtualAverage]
    rw [ih tailDistinct hits tailAbsent, ih tailDistinct (insert prime hits) insertAbsent]
    by_cases member : prime ∈ support
    · let remaining := support.erase prime
      have restEqual :
          (∏ p ∈ remaining,
            if p ∈ virtual then switchedCenteredMoment p (exponent p)
            else switchedCenteredCoordinate (insert prime hits) p ^ exponent p) =
            ∏ p ∈ remaining, term p :=
        prod_congr rfl fun p hp => sameRest p (mem_erase.mp hp).1
      have newEqual :
          (∏ p ∈ remaining,
            if p ∈ prime :: virtual then switchedCenteredMoment p (exponent p)
            else switchedCenteredCoordinate hits p ^ exponent p) =
            ∏ p ∈ remaining, term p :=
        prod_congr rfl fun p hp => newRest p (mem_erase.mp hp).1
      rw [← mul_prod_erase _ _ member, ← mul_prod_erase _ _ member, ← mul_prod_erase _ _ member]
      change _ = _
      rw [restEqual, newEqual]
      simp only [primeAbsent, ite_false, List.mem_cons_self, ite_true, switchedCenteredCoordinate,
        noHit, mem_insert_self, one_pow]
      rw [show switchedCenteredMoment prime (exponent prime) =
        switchedVirtualSurvival prime + (1 - switchedVirtualSurvival prime) *
          (2 - (prime : ℝ)) ^ exponent prime from rfl]
      change switchedVirtualSurvival prime * (1 * ∏ p ∈ remaining, term p) +
        (1 - switchedVirtualSurvival prime) *
          ((2 - (prime : ℝ)) ^ exponent prime * ∏ p ∈ remaining, term p) =
        (switchedVirtualSurvival prime + (1 - switchedVirtualSurvival prime) *
          (2 - (prime : ℝ)) ^ exponent prime) * ∏ p ∈ remaining, term p
      ring
    · have equalHit :
          (∏ p ∈ support,
            if p ∈ virtual then switchedCenteredMoment p (exponent p)
            else switchedCenteredCoordinate (insert prime hits) p ^ exponent p) =
            ∏ p ∈ support, term p :=
        prod_congr rfl fun p hp => sameRest p (fun equal => member (equal ▸ hp))
      have equalNew :
          (∏ p ∈ support,
            if p ∈ prime :: virtual then switchedCenteredMoment p (exponent p)
            else switchedCenteredCoordinate hits p ^ exponent p) =
            ∏ p ∈ support, term p :=
        prod_congr rfl fun p hp => newRest p (fun equal => member (equal ▸ hp))
      rw [equalHit, equalNew]
      change switchedVirtualSurvival prime * (∏ p ∈ support, term p) +
        (1 - switchedVirtualSurvival prime) * (∏ p ∈ support, term p) = ∏ p ∈ support, term p
      ring

def switchedPairedExponent (first second : Finset ℕ) (p : ℕ) : ℕ :=
  (if p ∈ first then 1 else 0) + (if p ∈ second then 1 else 0)

theorem switchedCenteredProduct_pair (first second : Finset ℕ) (coordinate : ℕ → ℝ) :
    (∏ p ∈ first, coordinate p) * (∏ p ∈ second, coordinate p) =
      ∏ p ∈ first ∪ second, coordinate p ^ switchedPairedExponent first second p := by
  simp_rw [switchedPairedExponent, pow_add]
  rw [Finset.prod_mul_distrib]
  simp only [pow_ite, pow_one, pow_zero, ← Finset.prod_filter]
  have onlyFirst : (first ∪ second).filter (· ∈ first) = first := by ext p; simp
  have onlySecond : (first ∪ second).filter (· ∈ second) = second := by ext p; simp
  rw [onlyFirst, onlySecond]

/-- A missing prime in exactly one Selberg index kills that pair. -/
theorem switchedVirtualAverage_pair_zero (virtual : List ℕ) (distinct : virtual.Nodup)
    (first second hits : Finset ℕ) (absent : ∀ p ∈ virtual, p ∉ hits)
    {prime : ℕ} (large : 2 < prime) (missing : prime ∈ virtual)
    (onlyOne : (prime ∈ first ∧ prime ∉ second) ∨ (prime ∈ second ∧ prime ∉ first)) :
    switchedVirtualAverage virtual
      (fun state => (∏ p ∈ first, switchedCenteredCoordinate state p) *
        (∏ p ∈ second, switchedCenteredCoordinate state p)) hits = 0 := by
  simp_rw [switchedCenteredProduct_pair]
  rw [switchedVirtualAverage_coordinateProduct virtual distinct _ _ hits absent]
  have inUnion : prime ∈ first ∪ second :=
    mem_union.mpr (onlyOne.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
  have exponentOne : switchedPairedExponent first second prime = 1 := by
    rcases onlyOne with ⟨firstOnly, secondAbsent⟩ | ⟨secondOnly, firstAbsent⟩ <;>
      simp [switchedPairedExponent, *]
  rw [← Finset.mul_prod_erase _ _ inUnion]
  simp [missing, exponentOne, switchedCenteredMoment_one large]

/-- The fixed actual coordinates stay outside the independent virtual average. -/
theorem switchedVirtualAverage_mixedProduct (virtual : List ℕ)
    (distinct : virtual.Nodup) (support : Finset ℕ) (exponent : ℕ → ℕ) (physical : ℕ → ℝ) :
    switchedVirtualAverage virtual (fun state =>
      ∏ p ∈ support, (if p ∈ virtual then switchedCenteredCoordinate state p else physical p) ^ exponent p) ∅ =
      ∏ p ∈ support, if p ∈ virtual then switchedCenteredMoment p (exponent p)
        else physical p ^ exponent p := by
  let virtualSupport := support.filter (· ∈ virtual)
  let physicalSupport := support.filter (· ∉ virtual)
  let physicalProduct := ∏ p ∈ physicalSupport, physical p ^ exponent p
  have split (state : Finset ℕ) :
      (∏ p ∈ support, (if p ∈ virtual then switchedCenteredCoordinate state p else physical p) ^ exponent p) =
      physicalProduct * ∏ p ∈ virtualSupport, switchedCenteredCoordinate state p ^ exponent p := by
    rw [← prod_filter_mul_prod_filter_not support (· ∈ virtual), mul_comm]
    congr 1
    · apply prod_congr rfl
      intro p member
      rw [ite_eq_right (mem_filter.mp member).2]
    · apply prod_congr rfl
      intro p member
      rw [ite_eq_left (mem_filter.mp member).2]
  simp_rw [split]
  rw [switchedVirtualAverage_mul_constant,
    switchedVirtualAverage_coordinateProduct virtual distinct virtualSupport exponent ∅ (by simp)]
  rw [← prod_filter_mul_prod_filter_not support (· ∈ virtual), mul_comm]
  congr 1
  · apply prod_congr rfl
    intro p member
    rw [ite_eq_left (mem_filter.mp member).2, ite_eq_left (mem_filter.mp member).2]
  · apply prod_congr rfl
    intro p member
    rw [ite_eq_right (mem_filter.mp member).2]

theorem switchedVirtualAverage_finsetSum {ι : Type*} (virtual : List ℕ)
    (indices : Finset ι) (value : ι → Finset ℕ → ℝ) (hits : Finset ℕ) :
    switchedVirtualAverage virtual (fun state => ∑ i ∈ indices, value i state) hits =
      ∑ i ∈ indices, switchedVirtualAverage virtual (value i) hits := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    induction virtual generalizing hits with
    | nil => rfl
    | cons prime rest ih => simp [switchedVirtualAverage, ih]
  | @insert index rest outside ih =>
    simp_rw [sum_insert outside]
    rw [switchedVirtualAverage_add, ih]

#print axioms switchedVirtualAverage_mixedProduct
#print axioms switchedVirtualAverage_finsetSum

#print axioms switchedVirtualAverage_coordinateProduct
#print axioms switchedVirtualAverage_pair_zero

end

end UnifiedSievePilot
