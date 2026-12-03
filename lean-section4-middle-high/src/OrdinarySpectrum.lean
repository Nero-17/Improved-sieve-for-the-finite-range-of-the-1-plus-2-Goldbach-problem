import OrdinaryRosser
import Mathlib.Tactic

open Finset

namespace UnifiedSievePilot

noncomputable section

/-- Coefficients obtained by choosing additional primes outside a fixed
conductor from an allowed family of moduli. -/
def ordinaryConductorCoefficient {α : Type*} [DecidableEq α] (family : Finset (Finset α))
    (conductor : Finset α) (density : α → ℝ) (degree : ℕ) : ℝ :=
  ∑ divisor ∈ family.filter (fun divisor => conductor ⊆ divisor ∧ (divisor \ conductor).card = degree),
    ∏ p ∈ divisor \ conductor, density p

/-- Counting every removable prime gives the successive-coefficient bound
for any downward-closed family of allowed prime sets. -/
theorem ordinaryConductorCoefficient_deletion {α : Type*} [DecidableEq α]
    (availablePrimes : Finset α) (family : Finset (Finset α)) (conductor : Finset α) (density : α → ℝ)
    (supported : ∀ divisor ∈ family, divisor ⊆ availablePrimes)
    (downward : ∀ divisor ∈ family, ∀ smaller ⊆ divisor, smaller ∈ family)
    (nonnegative : ∀ p ∈ availablePrimes, 0 ≤ density p) (degree : ℕ) :
    ((degree : ℝ) + 1) * ordinaryConductorCoefficient family conductor density (degree + 1) ≤
      (∑ p ∈ availablePrimes, density p) * ordinaryConductorCoefficient family conductor density degree := by
  classical
  let large := family.filter (fun divisor => conductor ⊆ divisor ∧ (divisor \ conductor).card = degree + 1)
  let small := family.filter (fun divisor => conductor ⊆ divisor ∧ (divisor \ conductor).card = degree)
  let source := large.sigma fun divisor => divisor \ conductor
  let remove := fun item : Σ _ : Finset α, α => (item.1.erase item.2, item.2)
  let weight := fun item : Finset α × α => density item.2 * ∏ p ∈ item.1 \ conductor, density p
  have eraseDifference (divisor : Finset α) (p : α) :
      divisor.erase p \ conductor = (divisor \ conductor).erase p := by
    ext q
    simp only [mem_sdiff, mem_erase]
    tauto
  have imageCovered : source.image remove ⊆ small.product availablePrimes := by
    intro item member
    obtain ⟨original, originalMember, rfl⟩ := mem_image.mp member
    obtain ⟨listed, extra⟩ := mem_sigma.mp originalMember
    obtain ⟨inFamily, retained, cardinal⟩ := mem_filter.mp listed
    obtain ⟨primeInDivisor, primeOutsideConductor⟩ := mem_sdiff.mp extra
    have kept : conductor ⊆ original.1.erase original.2 := by
      intro q qInConductor
      exact mem_erase.mpr ⟨fun equal => primeOutsideConductor (equal ▸ qInConductor), retained qInConductor⟩
    have size : (original.1.erase original.2 \ conductor).card = degree := by
      rw [eraseDifference, card_erase_of_mem extra, cardinal]
      omega
    exact mem_product.mpr ⟨mem_filter.mpr ⟨downward _ inFamily _ (erase_subset _ _), kept, size⟩,
      supported _ inFamily primeInDivisor⟩
  have injective : Set.InjOn remove (source : Set (Σ _ : Finset α, α)) := by
    intro x xMember y yMember equal
    rcases x with ⟨first, p⟩
    rcases y with ⟨second, q⟩
    have samePrime : p = q := congrArg Prod.snd equal
    subst q
    have firstPrime := (mem_sdiff.mp (mem_sigma.mp xMember).2).1
    have secondPrime := (mem_sdiff.mp (mem_sigma.mp yMember).2).1
    have eraseSame : first.erase p = second.erase p := congrArg Prod.fst equal
    have same := congrArg (fun divisor : Finset α => insert p divisor) eraseSame
    rw [insert_erase firstPrime, insert_erase secondPrime] at same
    change first = second at same
    subst second
    rfl
  have sourceValue : ((degree : ℝ) + 1) * ordinaryConductorCoefficient family conductor density (degree + 1) =
      ∑ item ∈ source, weight (remove item) := by
    unfold ordinaryConductorCoefficient source
    rw [Finset.mul_sum, Finset.sum_sigma]
    apply sum_congr rfl
    intro divisor member
    have cardinal := (mem_filter.mp member).2.2
    calc
      _ = ∑ p ∈ divisor \ conductor, ∏ q ∈ divisor \ conductor, density q := by
        rw [sum_const, nsmul_eq_mul, cardinal, Nat.cast_add, Nat.cast_one]
      _ = _ := by
        apply sum_congr rfl
        intro p pMember
        change _ = density p * ∏ q ∈ divisor.erase p \ conductor, density q
        rw [eraseDifference, Finset.mul_prod_erase _ _ pMember]
  have targetValue : (∑ item ∈ small.product availablePrimes, weight item) =
      (∑ p ∈ availablePrimes, density p) * ordinaryConductorCoefficient family conductor density degree := by
    unfold ordinaryConductorCoefficient weight
    change (∑ item ∈ small ×ˢ availablePrimes, density item.2 * ∏ p ∈ item.1 \ conductor, density p) = _
    simp only [Finset.sum_product]
    simp_rw [← Finset.sum_mul]
    rw [← Finset.mul_sum]
  rw [sourceValue, ← targetValue, ← Finset.sum_image injective]
  apply sum_le_sum_of_subset_of_nonneg imageCovered
  intro item member _
  obtain ⟨listed, primeMember⟩ := mem_product.mp member
  have setSupported := supported _ (mem_filter.mp listed).1
  exact mul_nonneg (nonnegative _ primeMember) (prod_nonneg fun p hp => nonnegative p (setSupported (mem_sdiff.mp hp).1))

/-- The conductorwise cancellation used by the degree-at-most-eight central
ordinary weights. The recurrence is the deletion count on the downward-closed
family of additional prime sets. -/
theorem ordinaryConductorwiseDominance {η densitySum : ℝ} (etaNonnegative : 0 ≤ η) (etaUpper : η ≤ 1)
    (tailBudget : (1 + η) * densitySum ≤ 2) (coefficient : ℕ → ℝ) (nonnegative : ∀ j, 0 ≤ coefficient j)
    (deletionCount : ∀ j : ℕ, j < 8 → ((j : ℝ) + 1) * coefficient (j + 1) ≤ densitySum * coefficient j) :
    |∑ j ∈ range 9, (-1 : ℝ)^j * coefficient j| ≤ ∑ j ∈ range 9, (-η)^j * coefficient j := by
  have factorNonnegative : 0 ≤ 1 + η := by linarith
  have pairStep {j : ℕ} (positive : 1 ≤ j) (upper : j < 8) :
      (1 + η) * coefficient (j + 1) ≤ coefficient j := by
    have scale := mul_le_mul_of_nonneg_left (deletionCount j upper) factorNonnegative
    have limit := mul_le_mul_of_nonneg_right tailBudget (nonnegative j)
    have castOrder : (2 : ℝ) ≤ (j : ℝ) + 1 := by
      exact_mod_cast (show 2 ≤ j + 1 by omega)
    have degree := mul_le_mul_of_nonneg_right castOrder (mul_nonneg factorNonnegative (nonnegative (j + 1)))
    nlinarith only [scale, limit, degree]
  have powerLe {j : ℕ} (positive : 1 ≤ j) : η^j ≤ η := by
    cases j with
    | zero => omega
    | succ j =>
      rw [pow_succ]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ etaNonnegative etaUpper) etaNonnegative
  have oddPair {j : ℕ} (positive : 1 ≤ j) (upper : j < 8) :
      (1 - η^(j + 1)) * coefficient (j + 1) ≤ (1 - η^j) * coefficient j := by
    have powerComparison : 1 - η^(j + 1) ≤ (1 + η) * (1 - η^j) := by
      rw [pow_succ]
      nlinarith only [powerLe positive]
    have scaleNonnegative : 0 ≤ 1 - η^j := sub_nonneg.mpr (pow_le_one₀ etaNonnegative etaUpper)
    calc
      _ ≤ ((1 + η) * (1 - η^j)) * coefficient (j + 1) :=
        mul_le_mul_of_nonneg_right powerComparison (nonnegative (j + 1))
      _ = (1 - η^j) * ((1 + η) * coefficient (j + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pairStep positive upper) scaleNonnegative
  have evenPair {j : ℕ} (positive : 1 ≤ j) (upper : j < 8) :
      (1 + η^(j + 1)) * coefficient (j + 1) ≤ (1 + η^j) * coefficient j := by
    have powerComparison : 1 + η^(j + 1) ≤ (1 + η) * (1 + η^j) := by
      rw [pow_succ]
      nlinarith only [etaNonnegative, pow_nonneg etaNonnegative j]
    have scaleNonnegative : 0 ≤ 1 + η^j := by positivity
    calc
      _ ≤ ((1 + η) * (1 + η^j)) * coefficient (j + 1) :=
        mul_le_mul_of_nonneg_right powerComparison (nonnegative (j + 1))
      _ = (1 + η^j) * ((1 + η) * coefficient (j + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pairStep positive upper) scaleNonnegative
  have evenZero : (1 + η) * coefficient 1 ≤ 2 * coefficient 0 := by
    have scale := mul_le_mul_of_nonneg_left (deletionCount 0 (by decide)) factorNonnegative
    have limit := mul_le_mul_of_nonneg_right tailBudget (nonnegative 0)
    norm_num at scale
    nlinarith only [scale, limit]
  apply abs_le.mpr
  constructor
  · have evenTwo := evenPair (j := 2) (by decide) (by decide)
    have evenFour := evenPair (j := 4) (by decide) (by decide)
    have evenSix := evenPair (j := 6) (by decide) (by decide)
    have terminal : 0 ≤ (1 + η^8) * coefficient 8 := mul_nonneg (by positivity) (nonnegative 8)
    norm_num [sum_range_succ] at evenTwo evenFour evenSix ⊢
    nlinarith only [evenZero, evenTwo, evenFour, evenSix, terminal]
  · have oddOne := oddPair (j := 1) (by decide) (by decide)
    have oddThree := oddPair (j := 3) (by decide) (by decide)
    have oddFive := oddPair (j := 5) (by decide) (by decide)
    have oddSeven := oddPair (j := 7) (by decide) (by decide)
    norm_num [sum_range_succ] at oddOne oddThree oddFive oddSeven ⊢
    nlinarith only [oddOne, oddThree, oddFive, oddSeven]

/-- The cancellation conclusion for actual coefficients of a downward-closed
family, with no hypothesis on the successive coefficients. -/
theorem ordinaryConductorCoefficient_dominance {α : Type*} [DecidableEq α]
    (availablePrimes : Finset α) (family : Finset (Finset α)) (conductor : Finset α) (density : α → ℝ)
    (supported : ∀ divisor ∈ family, divisor ⊆ availablePrimes)
    (downward : ∀ divisor ∈ family, ∀ smaller ⊆ divisor, smaller ∈ family)
    (nonnegative : ∀ p ∈ availablePrimes, 0 ≤ density p) {η : ℝ} (etaNonnegative : 0 ≤ η) (etaUpper : η ≤ 1)
    (tailBudget : (1 + η) * (∑ p ∈ availablePrimes, density p) ≤ 2) :
    |∑ j ∈ range 9, (-1 : ℝ)^j * ordinaryConductorCoefficient family conductor density j| ≤
      ∑ j ∈ range 9, (-η)^j * ordinaryConductorCoefficient family conductor density j := by
  apply ordinaryConductorwiseDominance etaNonnegative etaUpper tailBudget
  · intro degree
    unfold ordinaryConductorCoefficient
    apply sum_nonneg
    intro divisor member
    have divisorSupported := supported divisor (mem_filter.mp member).1
    exact prod_nonneg (fun p hp => nonnegative p (divisorSupported (mem_sdiff.mp hp).1))
  · exact fun degree _ => ordinaryConductorCoefficient_deletion availablePrimes family conductor density
      supported downward nonnegative degree

def ordinaryConductorPolynomial {α : Type*} [DecidableEq α] (family : Finset (Finset α))
    (conductor : Finset α) (density : α → ℝ) (value : ℝ) : ℝ :=
  ∑ divisor ∈ family.filter (conductor ⊆ ·), ∏ p ∈ divisor \ conductor, (-value) * density p

private theorem ordinaryConductorPolynomial_eq {α : Type*} [DecidableEq α] (family : Finset (Finset α))
    (conductor : Finset α) (density : α → ℝ) (value : ℝ) (degreeBound : ∀ divisor ∈ family, divisor.card ≤ 8) :
    ordinaryConductorPolynomial family conductor density value =
      ∑ j ∈ range 9, (-value)^j * ordinaryConductorCoefficient family conductor density j := by
  classical
  unfold ordinaryConductorPolynomial ordinaryConductorCoefficient
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro divisor member
  by_cases contains : conductor ⊆ divisor
  · simp only [contains, true_and, ite_true, Finset.prod_mul_distrib, Finset.prod_const]
    have size : (divisor \ conductor).card ≤ 8 := (card_le_card sdiff_subset).trans (degreeBound _ member)
    rw [Finset.sum_eq_single_of_mem (divisor \ conductor).card (mem_range.mpr (by omega))]
    · simp
    · intro j _ different
      simp [Ne.symm different]
  · simp only [contains, false_and, ite_false, Finset.sum_const_zero]

/-- Absolute conductorwise cancellation in the polynomial form used by the
physical finite sieve weights. -/
theorem ordinaryConductorPolynomial_dominance {α : Type*} [DecidableEq α]
    (availablePrimes : Finset α) (family : Finset (Finset α)) (conductor : Finset α) (density : α → ℝ)
    (supported : ∀ divisor ∈ family, divisor ⊆ availablePrimes) (degreeBound : ∀ divisor ∈ family, divisor.card ≤ 8)
    (downward : ∀ divisor ∈ family, ∀ smaller ⊆ divisor, smaller ∈ family)
    (nonnegative : ∀ p ∈ availablePrimes, 0 ≤ density p) {η : ℝ} (etaNonnegative : 0 ≤ η) (etaUpper : η ≤ 1)
    (tailBudget : (1 + η) * (∑ p ∈ availablePrimes, density p) ≤ 2) :
    |ordinaryConductorPolynomial family conductor density 1| ≤ ordinaryConductorPolynomial family conductor density η := by
  rw [ordinaryConductorPolynomial_eq family conductor density 1 degreeBound,
    ordinaryConductorPolynomial_eq family conductor density η degreeBound]
  exact ordinaryConductorCoefficient_dominance availablePrimes family conductor density
    supported downward nonnegative etaNonnegative etaUpper tailBudget

#print axioms ordinaryConductorwiseDominance
#print axioms ordinaryConductorCoefficient_deletion
#print axioms ordinaryConductorCoefficient_dominance
#print axioms ordinaryConductorPolynomial_dominance

private theorem conductorSum_reorder {α : Type*} [DecidableEq α] (primes : Finset α)
    (family : Finset (Finset α)) (density : α → ℝ) (value : ℝ) (weight : Finset α → ℝ)
    (supported : ∀ divisor ∈ family, divisor ⊆ primes) :
    (∑ conductor ∈ primes.powerset, ordinaryConductorPolynomial family conductor density value * weight conductor) =
      ∑ divisor ∈ family, ∑ conductor ∈ divisor.powerset, (∏ p ∈ divisor \ conductor, (-value) * density p) * weight conductor := by
  unfold ordinaryConductorPolynomial
  simp_rw [sum_filter, Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro divisor member
  have equal : primes.powerset.filter (· ⊆ divisor) = divisor.powerset := by
    ext conductor
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans (supported divisor member), h⟩⟩
  simp only [ite_mul, zero_mul]
  rw [← sum_filter, equal]

/-- Exact value of the finite positive conductor majorant, expanded in the
original sieve divisors. -/
theorem ordinaryConductorPolynomial_mass {α : Type*} [DecidableEq α] (primes : Finset α)
    (family : Finset (Finset α)) (density survival : α → ℝ) (value : ℝ)
    (supported : ∀ divisor ∈ family, divisor ⊆ primes) :
    (∑ conductor ∈ primes.powerset,
      ordinaryConductorPolynomial family conductor density value * ∏ p ∈ conductor, survival p) =
      ∑ divisor ∈ family, ∏ p ∈ divisor, (survival p - value * density p) := by
  rw [conductorSum_reorder primes family density value _ supported]
  apply sum_congr rfl
  intro divisor _
  rw [show (∏ p ∈ divisor, (survival p - value * density p)) =
      ∏ p ∈ divisor, (survival p + (-value) * density p) by simp [neg_mul, sub_eq_add_neg],
    Finset.prod_add]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem markedProduct_expansion {α : Type*} [DecidableEq α] (divisor : Finset α)
    (density survival logs : α → ℝ) (value : ℝ) :
    (∑ conductor ∈ divisor.powerset, (∏ p ∈ divisor \ conductor, (-value) * density p) *
      ((∏ p ∈ conductor, survival p) * ∑ p ∈ conductor, logs p)) =
      ∑ p ∈ divisor, (survival p * logs p) * ∏ q ∈ divisor.erase p, (survival q - value * density q) := by
  let term (conductor : Finset α) := (∏ p ∈ divisor \ conductor, (-value) * density p) * (∏ p ∈ conductor, survival p)
  have exchange : (∑ conductor ∈ divisor.powerset, term conductor * ∑ p ∈ conductor, logs p) =
      ∑ p ∈ divisor, ∑ conductor ∈ divisor.powerset,
        if p ∈ conductor then term conductor * logs p else 0 := by
    calc
      _ = ∑ conductor ∈ divisor.powerset, ∑ p ∈ divisor, if p ∈ conductor then term conductor * logs p else 0 := by
        apply sum_congr rfl
        intro conductor member
        rw [← sum_filter, Finset.mul_sum]
        have supported := mem_powerset.mp member
        have equal : divisor.filter (· ∈ conductor) = conductor := by
          ext p
          simp only [mem_filter, and_iff_right_iff_imp]
          exact fun member => supported member
        rw [equal]
      _ = _ := sum_comm
  simp_rw [← mul_assoc]
  rw [exchange]
  apply sum_congr rfl
  intro p member
  let rest := divisor.erase p
  have fresh : p ∉ rest := Finset.notMem_erase p divisor
  have decomposed : divisor = insert p rest := (insert_erase member).symm
  rw [decomposed, sum_powerset_insert fresh, ← sum_add_distrib]
  have terms (subset : Finset α) (fromRest : subset ∈ rest.powerset) :
      (if p ∈ subset then term subset * logs p else 0) +
        (if p ∈ insert p subset then term (insert p subset) * logs p else 0) =
        (survival p * logs p) * ((∏ q ∈ subset, survival q) * ∏ q ∈ rest \ subset, (-value) * density q) := by
    have missing : p ∉ subset := fun member => fresh (mem_powerset.mp fromRest member)
    have remaining : divisor \ insert p subset = rest \ subset := by
      ext q
      simp only [rest, mem_sdiff, mem_insert, mem_erase, not_or]
      tauto
    rw [ite_eq_right missing, ite_eq_left (mem_insert_self _ _), zero_add]
    unfold term
    rw [remaining, prod_insert missing]
    ring
  rw [show (insert p rest).erase p = rest from erase_insert fresh, sum_congr rfl terms, ← Finset.mul_sum]
  congr 1
  rw [show (∏ q ∈ rest, (survival q - value * density q)) =
      ∏ q ∈ rest, (survival q + (-value) * density q) by simp [neg_mul, sub_eq_add_neg], Finset.prod_add]

/-- Exact first logarithmic moment of the same positive conductor majorant. -/
theorem ordinaryConductorPolynomial_logMoment {α : Type*} [DecidableEq α] (primes : Finset α)
    (family : Finset (Finset α)) (density survival logs : α → ℝ) (value : ℝ)
    (supported : ∀ divisor ∈ family, divisor ⊆ primes) :
    (∑ conductor ∈ primes.powerset, ordinaryConductorPolynomial family conductor density value *
      ((∏ p ∈ conductor, survival p) * ∑ p ∈ conductor, logs p)) =
      ∑ divisor ∈ family, ∑ p ∈ divisor, (survival p * logs p) *
        ∏ q ∈ divisor.erase p, (survival q - value * density q) := by
  rw [conductorSum_reorder primes family density value _ supported]
  exact sum_congr rfl (fun divisor _ => markedProduct_expansion divisor density survival logs value)

#print axioms ordinaryConductorPolynomial_mass
#print axioms ordinaryConductorPolynomial_logMoment

def ordinaryPrimeDensity (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

private theorem ordinaryPrimeDensity_nonneg {p : ℕ} (odd : 2 < p) :
    0 ≤ ordinaryPrimeDensity p := by
  have lower : (2 : ℝ) < p := by exact_mod_cast odd
  unfold ordinaryPrimeDensity
  exact div_nonneg zero_le_one (by linarith)

/-- Exact absolute mass and first log moment after the common phases have
been removed. Each product now uses positive factors (1-2g_p) for (p>7). -/
theorem ordinaryActualConductorMoments (primes : Finset ℕ) (family : Finset (Finset ℕ))
    (supported : ∀ divisor ∈ family, divisor ⊆ primes)
    (degree : ∀ divisor ∈ family, divisor.card ≤ 8)
    (downward : ∀ divisor ∈ family, ∀ smaller ⊆ divisor, smaller ∈ family)
    (odd : ∀ p ∈ primes, 2 < p)
    (densityBound : (∑ p ∈ primes, ordinaryPrimeDensity p) ≤ 1) :
    (∑ conductor ∈ primes.powerset,
      |ordinaryConductorPolynomial family conductor ordinaryPrimeDensity 1| *
        ∏ p ∈ conductor, (1 - ordinaryPrimeDensity p)) =
      (∑ divisor ∈ family, ∏ p ∈ divisor, (1 - 2 * ordinaryPrimeDensity p)) ∧
    (∑ conductor ∈ primes.powerset,
      |ordinaryConductorPolynomial family conductor ordinaryPrimeDensity 1| *
        ((∏ p ∈ conductor, (1 - ordinaryPrimeDensity p)) *
          ∑ p ∈ conductor, Real.log (p : ℝ))) =
      (∑ divisor ∈ family, ∑ p ∈ divisor,
        ((1 - ordinaryPrimeDensity p) * Real.log (p : ℝ)) *
          ∏ q ∈ divisor.erase p, (1 - 2 * ordinaryPrimeDensity q)) := by
  have coefficientNonnegative (conductor : Finset ℕ) :
      0 ≤ ordinaryConductorPolynomial family conductor ordinaryPrimeDensity 1 := by
    apply (abs_nonneg _).trans
    apply ordinaryConductorPolynomial_dominance primes family conductor ordinaryPrimeDensity
      supported degree downward (fun p member => ordinaryPrimeDensity_nonneg (odd p member))
      (by norm_num) le_rfl
    linarith only [densityBound]
  have localIdentity (p : ℕ) :
      (1 - ordinaryPrimeDensity p) - 1 * ordinaryPrimeDensity p = 1 - 2 * ordinaryPrimeDensity p := by ring
  constructor
  · simp_rw [abs_of_nonneg (coefficientNonnegative _)]
    simpa only [localIdentity] using
      ordinaryConductorPolynomial_mass primes family ordinaryPrimeDensity
        (fun p => 1 - ordinaryPrimeDensity p) 1 supported
  · simp_rw [abs_of_nonneg (coefficientNonnegative _)]
    simpa only [localIdentity] using
      ordinaryConductorPolynomial_logMoment primes family ordinaryPrimeDensity
        (fun p => 1 - ordinaryPrimeDensity p) (fun p => Real.log (p : ℝ)) 1 supported

#print axioms ordinaryActualConductorMoments

end

end UnifiedSievePilot
