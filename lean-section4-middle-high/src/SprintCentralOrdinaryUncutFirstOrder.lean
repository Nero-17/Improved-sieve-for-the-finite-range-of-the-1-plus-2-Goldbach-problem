import SprintCentralOrdinaryUncutStage

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

def centralUncutStageIncrement (treated : Finset ℕ) (p : ℕ) (radius : ℝ) : ℝ :=
  2 * centralUncutStageHarmonic treated (radius / (p : ℝ)) -
    centralUncutStageHarmonic treated (radius / (p : ℝ)^2)

private theorem centralUncut_increment_nonnegative {treated : Finset ℕ} {p : ℕ}
    (admissible : ∀ q ∈ treated, CentralUncutAdmissible q) (prime : CentralUncutAdmissible p)
    {radius : ℝ} (nonnegative : 0 ≤ radius) : 0 ≤ centralUncutStageIncrement treated p radius := by
  have positive : (0 : ℝ) < p := Nat.cast_pos.mpr prime.1.pos
  have one : (1 : ℝ) ≤ p := by exact_mod_cast prime.1.one_le
  have order : radius / (p : ℝ)^2 ≤ radius / (p : ℝ) := by
    apply div_le_div_of_nonneg_left nonnegative positive
    rw [pow_two]
    exact le_mul_of_one_le_right positive.le one
  have compared := centralUncutStage_mono admissible order
  have nonneg := centralUncutStage_nonnegative admissible (radius / (p : ℝ))
  unfold centralUncutStageIncrement
  linarith only [compared, nonneg]

private theorem centralUncut_increment_insert {treated : Finset ℕ} {p q : ℕ}
    (admissible : ∀ k ∈ treated, CentralUncutAdmissible k) (prime : CentralUncutAdmissible p)
    (newPrime : CentralUncutAdmissible q) (fresh : q ∉ treated)
    {radius : ℝ} (nonnegative : 0 ≤ radius) :
    centralUncutStageIncrement treated p radius ≤ centralUncutStageIncrement (insert q treated) p radius := by
  let common := radius / ((p : ℝ) * (q : ℝ))
  have pPositive : (0 : ℝ) < p := Nat.cast_pos.mpr prime.1.pos
  have qPositive : (0 : ℝ) < q := Nat.cast_pos.mpr newPrime.1.pos
  have commonNN : 0 ≤ common := div_nonneg nonnegative (mul_pos pPositive qPositive).le
  have oneP : (1 : ℝ) ≤ p := by exact_mod_cast prime.1.one_le
  have oneQ : (1 : ℝ) ≤ q := by exact_mod_cast newPrime.1.one_le
  have pComparison := centralUncutStage_mono admissible (div_le_self commonNN oneP)
  have qComparison := centralUncutStage_mono admissible (div_le_self commonNN oneQ)
  have finalPositive := centralUncutStage_nonnegative admissible (common / ((p : ℝ) * (q : ℝ)))
  have difference : 0 ≤ 4 * centralUncutStageHarmonic treated common -
      2 * centralUncutStageHarmonic treated (common / (p : ℝ)) -
      2 * centralUncutStageHarmonic treated (common / (q : ℝ)) +
      centralUncutStageHarmonic treated (common / ((p : ℝ) * (q : ℝ))) := by
    linarith only [pComparison, qComparison, finalPositive]
  apply sub_nonneg.mp
  unfold centralUncutStageIncrement
  rw [centralUncutStage_insert admissible newPrime fresh (radius / (p : ℝ)),
    centralUncutStage_insert admissible newPrime fresh (radius / (p : ℝ)^2),
    show (radius / (p : ℝ)) / (q : ℝ) = common by unfold common; ring,
    show (radius / (p : ℝ)) / (q : ℝ)^2 = common / (q : ℝ) by unfold common; ring,
    show (radius / (p : ℝ)^2) / (q : ℝ) = common / (p : ℝ) by unfold common; ring,
    show (radius / (p : ℝ)^2) / (q : ℝ)^2 = common / ((p : ℝ) * (q : ℝ)) by unfold common; ring]
  convert mul_nonneg (centralUncutCorrection_nonneg newPrime) difference using 1
  ring

private theorem centralUncut_increment_from_base {treated : Finset ℕ} {p : ℕ}
    (admissible : ∀ q ∈ treated, CentralUncutAdmissible q) (prime : CentralUncutAdmissible p)
    {radius : ℝ} (nonnegative : 0 ≤ radius) :
    centralUncutStageIncrement ∅ p radius ≤ centralUncutStageIncrement treated p radius := by
  induction treated using Finset.induction_on with
  | empty => exact le_rfl
  | @insert q treated fresh recurse =>
    have old (k : ℕ) (member : k ∈ treated) := admissible k (mem_insert_of_mem member)
    exact (recurse old).trans (centralUncut_increment_insert old prime
      (admissible q (mem_insert_self _ _)) fresh nonnegative)

/-- The first-order shifts may be evaluated at the bare wheel. Every
pairwise change of one still-untreated prime is nonnegative. -/
theorem centralUncut_firstOrder {treated : Finset ℕ} {radius : ℝ}
    (admissible : ∀ p ∈ treated, CentralUncutAdmissible p) (nonnegative : 0 ≤ radius) :
    tailThirtyHarmonic radius + (∑ p ∈ treated, centralUncutCorrection p *
      (2 * tailThirtyHarmonic (radius / (p : ℝ)) - tailThirtyHarmonic (radius / (p : ℝ)^2))) ≤
      centralUncutStageHarmonic treated radius := by
  simp_rw [← centralUncutStage_empty]
  change centralUncutStageHarmonic ∅ radius + (∑ p ∈ treated,
    centralUncutCorrection p * centralUncutStageIncrement ∅ p radius) ≤ _
  induction treated using Finset.induction_on with
  | empty => simp
  | @insert p treated fresh recurse =>
    have old (q : ℕ) (member : q ∈ treated) := admissible q (mem_insert_of_mem member)
    have prime := admissible p (mem_insert_self _ _)
    have increment := mul_le_mul_of_nonneg_left (centralUncut_increment_from_base old prime nonnegative)
      (centralUncutCorrection_nonneg prime)
    rw [sum_insert fresh, centralUncutStage_insert old prime fresh]
    change _ ≤ centralUncutStageHarmonic treated radius +
      centralUncutCorrection p * centralUncutStageIncrement treated p radius
    linarith only [recurse old, increment]

private theorem centralUncut_stage_insert_mono {treated : Finset ℕ} {p : ℕ}
    (admissible : ∀ q ∈ treated, CentralUncutAdmissible q)
    (prime : CentralUncutAdmissible p) (fresh : p ∉ treated)
    {radius : ℝ} (nonnegative : 0 ≤ radius) :
    centralUncutStageHarmonic treated radius ≤ centralUncutStageHarmonic (insert p treated) radius := by
  rw [centralUncutStage_insert admissible prime fresh]
  exact le_add_of_nonneg_right (mul_nonneg (centralUncutCorrection_nonneg prime)
    (centralUncut_increment_nonnegative admissible prime nonnegative))

/-- Treating further admissible primes only raises the complete reciprocal mass. -/
theorem centralUncut_stage_subset {smaller larger : Finset ℕ} {radius : ℝ}
    (included : smaller ⊆ larger) (admissible : ∀ p ∈ larger, CentralUncutAdmissible p)
    (nonnegative : 0 ≤ radius) :
    centralUncutStageHarmonic smaller radius ≤ centralUncutStageHarmonic larger radius := by
  have compatible (extra : Finset ℕ) (contained : extra ⊆ larger \ smaller) :
      centralUncutStageHarmonic smaller radius ≤ centralUncutStageHarmonic (smaller ∪ extra) radius := by
    induction extra using Finset.induction_on with
    | empty => simp
    | @insert p rest fresh recurse =>
      have oldSubset : rest ⊆ larger \ smaller := fun q member => contained (mem_insert_of_mem member)
      have belongs := mem_sdiff.mp (contained (mem_insert_self p rest))
      have absent : p ∉ smaller ∪ rest := by simp [belongs.2, fresh]
      have valid (q : ℕ) (member : q ∈ smaller ∪ rest) := admissible q
        ((mem_union.mp member).elim (fun h => included h) (fun h => (mem_sdiff.mp (oldSubset h)).1))
      have identity : smaller ∪ insert p rest = insert p (smaller ∪ rest) := by
        ext q
        simp only [mem_insert, mem_union]
        tauto
      rw [identity]
      exact (recurse oldSubset).trans (centralUncut_stage_insert_mono valid
        (admissible p belongs.1) absent nonnegative)
  have full : smaller ∪ (larger \ smaller) = larger := by
    ext q
    rw [mem_union, mem_sdiff]
    have direction : q ∈ smaller → q ∈ larger := fun member => included member
    tauto
  have applied := compatible (larger \ smaller) (by rfl)
  rwa [full] at applied

#print axioms centralUncut_firstOrder
#print axioms centralUncut_stage_subset

end

end UnifiedSievePilot
