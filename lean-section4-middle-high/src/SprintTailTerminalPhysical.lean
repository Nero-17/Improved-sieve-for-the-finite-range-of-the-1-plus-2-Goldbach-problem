import SprintTailTerminalAtoms
import SprintOrdinaryAPPrincipal

namespace UnifiedSievePilot

open Finset
open ChenSections.LowerSwitchedProofCharacters (modulus)
open scoped Classical

noncomputable section

def sprintTailTerminalInputs (N : ℕ) (bases : Finset ℕ) : Finset ℕ :=
  (range N).filter (fun n => n.Coprime N ∧ ∀ p ∈ bases, ¬p ∣ n)

def sprintTailTerminalAPError (N : ℕ) (bases fixed children : Finset ℕ) : ℝ :=
  ordinaryHeadAPError N (modulus fixed) bases -
    ∑ p ∈ children, ordinaryHeadAPError N (modulus (insert p fixed)) bases

def sprintTailTerminalPrincipal (N : ℕ) (selected : Finset ℕ) : ℂ :=
  if selected = ∅ then (N : ℂ) / 6 * (ordinaryHeadVolume N : ℂ) else 0

def sprintTailTerminalCenteredError (N : ℕ) (bases selected : Finset ℕ) : ℂ :=
  (∑ n ∈ sprintTailTerminalInputs N bases, (ordinaryMangoldtWeight N n : ℂ) *
    sprintTailTerminalCentered N n (ordinaryActiveHead N) selected) -
    sprintTailTerminalPrincipal N selected

theorem sprintTailTerminal_activeDensity {N p : ℕ} (odd : 2 < p) (active : ¬p ∣ N) :
    ordinaryLocalDensity N p = ordinaryPrimeDensity p := by
  simp [ordinaryLocalDensity, ordinaryPrimeDensity, rootPrimeDensity, odd, active]

private theorem tailTerminalAPPrincipal_eq {N : ℕ} (fixed : Finset ℕ)
    (valid : ∀ p ∈ fixed, p.Prime ∧ 2 < p ∧ ¬p ∣ N) :
    ordinaryAPPrincipal N (modulus fixed) = (N : ℝ) / 6 * ∏ p ∈ fixed, ordinaryPrimeDensity p := by
  unfold modulus
  rw [ordinaryAPPrincipal_eq_density, ordinaryAPDensity_prime_product N fixed
    (fun p hp => (valid p hp).1) (fun p hp => (valid p hp).2.1)]
  congr 1
  exact prod_congr rfl (fun p hp => sprintTailTerminal_activeDensity (valid p hp).2.1 (valid p hp).2.2)

private theorem tailTerminalProduct_indicator (N n : ℕ) (fixed : Finset ℕ)
    (valid : ∀ p ∈ fixed, p.Prime) :
    (∏ p ∈ fixed, if p ∣ N - n then (1 : ℂ) else 0) =
      if modulus fixed ∣ N - n then 1 else 0 := by
  by_cases yes : modulus fixed ∣ N - n
  · rw [if_pos yes]
    exact prod_eq_one (fun p hp => if_pos ((ordinaryAP_prime_product_dvd valid _).mp yes p hp))
  · rw [if_neg yes]
    have witness : ¬∀ p ∈ fixed, p ∣ N - n :=
      fun all => yes ((ordinaryAP_prime_product_dvd valid _).mpr all)
    push Not at witness
    obtain ⟨p, hp, no⟩ := witness
    exact prod_eq_zero hp (if_neg no)

private theorem tailTerminalPrunedHead_indicator {N : ℕ} (even : Even N) (bases fixed : Finset ℕ)
    (prime : ∀ p ∈ fixed, p.Prime) :
    (ordinaryPrunedHeadColumn N 1 (modulus fixed) bases : ℂ) =
      ∑ n ∈ sprintTailTerminalInputs N bases, (ordinaryMangoldtWeight N n : ℂ) *
        ((if ∀ p ∈ ordinaryActiveHead N, ¬ p ∣ N - n then 1 else 0) *
          ∏ p ∈ fixed, if p ∣ N - n then (1 : ℂ) else 0) := by
  rw [ordinaryPrunedHeadColumn_eq_active_head even, Complex.ofReal_sum]
  have indexes : (range N).filter (fun n => n.Coprime N ∧ (∀ p ∈ bases, ¬p ∣ n) ∧
        1 ∣ N - n ∧ modulus fixed ∣ N - n ∧ ∀ p ∈ ordinaryHeadPrimes, ¬p ∣ N → ¬p ∣ N - n) =
      (sprintTailTerminalInputs N bases).filter
        (fun n => modulus fixed ∣ N - n ∧ ∀ p ∈ ordinaryActiveHead N, ¬p ∣ N - n) := by
    ext n
    simp only [sprintTailTerminalInputs, ordinaryActiveHead, mem_filter, one_dvd, true_and, and_imp]
    tauto
  rw [indexes, sum_filter]
  apply sum_congr rfl
  intro n _
  rw [tailTerminalProduct_indicator N n fixed prime]
  by_cases hit : modulus fixed ∣ N - n <;>
    by_cases head : ∀ p ∈ ordinaryActiveHead N, ¬p ∣ N - n <;> simp [hit, head]

private theorem tailTerminalLinear_sub (fixed children : Finset ℕ) (left right : Finset ℕ → ℂ) :
    sprintTailTerminalLinear fixed children (fun selected => left selected - right selected) =
      sprintTailTerminalLinear fixed children left - sprintTailTerminalLinear fixed children right := by
  unfold sprintTailTerminalLinear
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro selected _
  rw [← mul_sub]
  congr 1
  simp only [mul_sub, sum_sub_distrib]
  ring

private theorem tailTerminalLinear_principal (N : ℕ) (fixed children : Finset ℕ) :
    sprintTailTerminalLinear fixed children (sprintTailTerminalPrincipal N) =
      (∏ p ∈ fixed, (ordinaryPrimeDensity p : ℂ)) *
        (sprintTailTerminalChildConstant children : ℂ) * ((N : ℂ) / 6 * (ordinaryHeadVolume N : ℂ)) := by
  unfold sprintTailTerminalLinear sprintTailTerminalPrincipal
  have zero (selected : Finset ℕ) : ∑ p ∈ children, (ordinaryPrimeDensity p : ℂ) *
      (if insert p selected = ∅ then (N : ℂ) / 6 * (ordinaryHeadVolume N : ℂ) else 0) = 0 := by simp
  simp_rw [zero, add_zero]
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp; ring
  · intro selected _ distinct
    simp [distinct]

set_option maxHeartbeats 1200000 in
/-- Exact physical signed AP error of an accepted last-tested block, prior
to any triangle inequality in the primitive conductor. -/
theorem sprintTailTerminal_signedAP_eq_centered {N : ℕ} (even : Even N) (bases fixed children : Finset ℕ)
    (separate : Disjoint fixed children)
    (valid : ∀ p ∈ fixed ∪ children, p.Prime ∧ 7 < p ∧ ¬p ∣ N) :
    (sprintTailTerminalAPError N bases fixed children : ℂ) =
      sprintTailTerminalLinear fixed children (sprintTailTerminalCenteredError N bases) := by
  let head := ordinaryActiveHead N
  let inputs := sprintTailTerminalInputs N bases
  let weight (n : ℕ) := (ordinaryMangoldtWeight N n : ℂ)
  let rawSelected (chosen : Finset ℕ) := ∑ n ∈ inputs, weight n * sprintTailTerminalCentered N n head chosen
  have fullHead {selected : Finset ℕ} (contained : selected ⊆ fixed ∪ children) :
      (modulus selected).Coprime (∏ p ∈ ordinaryHeadPrimes, p) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro headPrime hh
    obtain ⟨_, bound, prime⟩ := (mem_ordinaryHeadPrimes_iff headPrime).mp hh
    exact (Nat.coprime_primes (valid p (contained hp)).1 prime).mpr (by
      intro equal
      exact (not_le_of_gt (valid p (contained hp)).2.1) (equal ▸ bound))
  have headed {selected : Finset ℕ} (contained : selected ⊆ fixed ∪ children) :
      ordinaryPrunedHeadColumn N 1 (modulus selected) bases =
        ((N : ℝ) / 6 * ∏ p ∈ selected, ordinaryPrimeDensity p) * ordinaryHeadVolume N +
          ordinaryHeadAPError N (modulus selected) bases := by
    have formula := ordinaryPrunedHeadColumn_eq_principal_APError even bases
      (Nat.coprime_one_left (modulus selected)) (by simpa using fullHead contained)
    rw [one_mul, tailTerminalAPPrincipal_eq selected (fun p hp =>
      ⟨(valid p (contained hp)).1, (by decide : 2 < 7).trans (valid p (contained hp)).2.1,
        (valid p (contained hp)).2.2⟩)] at formula
    exact formula
  have eachChild (p : ℕ) (member : p ∈ children) : insert p fixed ⊆ fixed ∪ children := by
    intro q hq
    rcases mem_insert.mp hq with rfl | belongs
    · exact mem_union_right _ member
    · exact mem_union_left _ belongs
  have expanded :
      (ordinaryPrunedHeadColumn N 1 (modulus fixed) bases : ℂ) -
        ∑ p ∈ children, (ordinaryPrunedHeadColumn N 1 (modulus (insert p fixed)) bases : ℂ) =
        sprintTailTerminalLinear fixed children rawSelected := by
    rw [tailTerminalPrunedHead_indicator even bases fixed (fun p hp => (valid p (mem_union_left _ hp)).1)]
    have childrenIdentity :
        (∑ p ∈ children, (ordinaryPrunedHeadColumn N 1 (modulus (insert p fixed)) bases : ℂ)) =
          ∑ p ∈ children, ∑ n ∈ inputs, weight n *
            ((if ∀ q ∈ head, ¬q ∣ N - n then 1 else 0) *
              ((if p ∣ N - n then (1 : ℂ) else 0) * ∏ q ∈ fixed, if q ∣ N - n then (1 : ℂ) else 0)) := by
      apply sum_congr rfl
      intro p member
      have absent : p ∉ fixed := fun present => disjoint_left.mp separate present member
      rw [tailTerminalPrunedHead_indicator even bases _ (fun q hq => (valid q (eachChild p member hq)).1)]
      simp only [prod_insert absent, head, inputs, weight]
    rw [childrenIdentity, sum_comm, ← sum_sub_distrib, ← sprintTailTerminal_linear_sum]
    apply sum_congr rfl
    intro n _
    rw [← sprintTailTerminal_multiplier_eq_centered N n head fixed children separate (fun p hp => (valid p hp).1)]
    unfold sprintTailTerminalMultiplier
    let flag : ℂ := if ∀ q ∈ head, ¬q ∣ N - n then 1 else 0
    let atom (p : ℕ) : ℂ := if p ∣ N - n then 1 else 0
    let mandatory := ∏ p ∈ fixed, atom p
    change weight n * (flag * mandatory) -
      (∑ p ∈ children, weight n * (flag * (atom p * mandatory))) =
        weight n * (flag * mandatory * (1 - ∑ p ∈ children, atom p))
    have point (p : ℕ) : weight n * (flag * (atom p * mandatory)) =
        (weight n * (flag * mandatory)) * atom p := by ring
    rw [sum_congr rfl (fun p _ => point p), ← mul_sum]
    ring
  have childCosts :
      (∑ p ∈ children, (ordinaryPrunedHeadColumn N 1 (modulus (insert p fixed)) bases : ℂ)) =
        ∑ p ∈ children,
          ((N : ℂ) / 6 * (∏ q ∈ fixed, (ordinaryPrimeDensity q : ℂ)) *
            (ordinaryHeadVolume N : ℂ) * (ordinaryPrimeDensity p : ℂ) +
            (ordinaryHeadAPError N (modulus (insert p fixed)) bases : ℂ)) := by
    apply sum_congr rfl
    intro p hp
    rw [headed (eachChild p hp), Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_prod,
      prod_insert (fun present => disjoint_left.mp separate present hp)]
    ring
  rw [childCosts, headed (subset_union_left : fixed ⊆ fixed ∪ children),
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_prod, sum_add_distrib, ← mul_sum] at expanded
  unfold sprintTailTerminalAPError sprintTailTerminalCenteredError
  rw [Complex.ofReal_sub, Complex.ofReal_sum, tailTerminalLinear_sub, tailTerminalLinear_principal,
    sprintTailTerminalChildConstant, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum]
  change _ = sprintTailTerminalLinear fixed children rawSelected - _
  rw [← expanded]
  ring

#print axioms sprintTailTerminal_signedAP_eq_centered

end

end UnifiedSievePilot
