import OrdinaryHighHeadPoint
import OrdinaryHead35Spectrum

namespace UnifiedSievePilot

open Finset
open ChenSections.LowerSwitchedProofCharacters (modulus)
open ChenSections.PrimitiveCharacters (primitiveFamily)
open scoped Classical

noncomputable section

theorem ordinaryHighHeadExpansion_mass (head conductor selected : Finset ℕ) (separate : Disjoint conductor selected)
    (valid : ∀ p ∈ conductor ∪ selected, p.Prime ∧ 3 ≤ p) :
    ordinaryHighHeadExpansionCoefficient head conductor * ((primitiveFamily (modulus (conductor ∪ selected))).card : ℝ) =
      (∏ p ∈ head, (1 - ordinaryPrimeDensity p)) * ∏ p ∈ selected, ((p : ℝ) - 2) := by
  rw [ordinaryCRTPrimitiveCard_eq_product _ valid, Finset.prod_union separate, ordinaryHighHeadExpansionCoefficient,
    mul_assoc, ← mul_assoc (∏ p ∈ conductor, _), ← Finset.prod_mul_distrib]
  have cancel : (∏ p ∈ conductor, (1 / ((p : ℝ) - 2)) * ((p : ℝ) - 2)) = 1 := by
    apply Finset.prod_eq_one
    intro p member
    have large : (3 : ℝ) ≤ p := by exact_mod_cast (valid p (Finset.mem_union_left _ member)).2
    exact div_mul_cancel₀ 1 (by linarith only [large])
  rw [cancel, one_mul]

private theorem ordinaryHighHead_log3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
private theorem ordinaryHighHead_log5 : 0 ≤ Real.log (5 : ℝ) := Real.log_nonneg (by norm_num)

/-- The full 3/5 bound covers every active subset after deleting the head
primes dividing N. In particular the omitted 3 case has the same absolute
bound and a smaller log charge. -/
theorem ordinaryHighActiveHead_moments {head : Finset ℕ} (supported : head ⊆ ordinaryHighSpectrumHead) :
    let volume := ∏ p ∈ head, (1 - ordinaryPrimeDensity p)
    0 ≤ volume ∧
    volume * (head.powerset.card : ℝ) ≤ 3 / 2 ∧
    volume * (∑ d ∈ head.powerset, Real.log (modulus d : ℝ)) ≤ (3 / 2 : ℝ) * (Real.log 15 / 2) := by
  have headCases : head = ∅ ∨ head = {3} ∨ head = {5} ∨ head = {3, 5} := by
    have members (p : ℕ) (member : p ∈ head) : p = 3 ∨ p = 5 := by
      simpa [ordinaryHighSpectrumHead] using supported member
    by_cases three : 3 ∈ head <;> by_cases five : 5 ∈ head
    · right; right; right; ext p
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨members p, fun cases => cases.elim (fun h => h ▸ three) (fun h => h ▸ five)⟩
    · right; left; ext p
      simp only [Finset.mem_singleton]
      exact ⟨fun member => (members p member).resolve_right (fun h => five (h ▸ member)), fun h => h ▸ three⟩
    · right; right; left; ext p
      simp only [Finset.mem_singleton]
      exact ⟨fun member => (members p member).resolve_left (fun h => three (h ▸ member)), fun h => h ▸ five⟩
    · left; apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p member
      exact (members p member).elim (fun h => three (h ▸ member)) (fun h => five (h ▸ member))
  have logProduct : Real.log (15 : ℝ) = Real.log 3 + Real.log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have threeSubsets : ({3} : Finset ℕ).powerset = {∅, {3}} := by decide +kernel
  have fiveSubsets : ({5} : Finset ℕ).powerset = {∅, {5}} := by decide +kernel
  have bothSubsets : ({3, 5} : Finset ℕ).powerset = {∅, {3}, {5}, {3, 5}} := by decide +kernel
  have bothCard : ({∅, {3}, {5}, {3, 5}} : Finset (Finset ℕ)).card = 4 := by decide +kernel
  rcases headCases with same | same | same | same <;>
    rw [same] <;>
    simp (disch := decide) only [threeSubsets, fiveSubsets, bothSubsets, Finset.powerset_empty,
      Finset.prod_empty, Finset.prod_insert, Finset.prod_singleton, Finset.card_powerset, Nat.cast_pow,
      Finset.sum_insert, Finset.sum_singleton, modulus, ordinaryPrimeDensity, Real.log_one] <;>
    norm_num [bothCard, logProduct] <;>
    linarith only [ordinaryHighHead_log3, ordinaryHighHead_log5]

#print axioms ordinaryHighHeadExpansion_mass
#print axioms ordinaryHighActiveHead_moments

end

end UnifiedSievePilot
