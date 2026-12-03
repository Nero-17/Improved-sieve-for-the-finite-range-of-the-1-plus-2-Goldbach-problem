import OrdinarySquare

namespace UnifiedSievePilot

noncomputable section

def ordinarySquarePrincipal (primes : Finset ℕ) (constant : ℝ) (weight : ℕ → ℝ) : ℝ :=
  constant ^ 2 + ∑ p ∈ primes, ((p : ℝ) - 2) * weight p ^ 2

def ordinarySquareLinear (constant weight : ℝ) (p : ℕ) : ℝ :=
  2 * constant * weight - ((p : ℝ) - 3) * weight ^ 2

/-- The constant, single-prime and ordered two-prime coefficients in the
actual marked numerator. The ordered sum accounts for both cross terms. -/
theorem ordinaryMarkedSquare_coefficients (primes : Finset ℕ) (radius : ℝ) (hit : ℕ → Prop) :
    let constant := 1 - 1 / radius
    let weight := ordinarySquarePrimeWeight radius
    let centered := fun p => ordinaryCentered p (hit p)
    ordinaryMarkedSquareNumerator primes radius hit =
      ordinarySquarePrincipal primes constant weight +
        (∑ p ∈ primes, ordinarySquareLinear constant (weight p) p * centered p) +
        ∑ p ∈ primes, ∑ q ∈ primes.erase p,
          (weight p * centered p) * (weight q * centered q) := by
  classical
  dsimp only
  let constant := 1 - 1 / radius
  let weight := ordinarySquarePrimeWeight radius
  let centered := fun p => ordinaryCentered p (hit p)
  let term := fun p => weight p * centered p
  rw [ordinaryMarkedSquareNumerator_expansion]
  dsimp only
  have inner (p : ℕ) (member : p ∈ primes) :
      (∑ q ∈ primes, if p = q then weight p ^ 2 * (((p : ℝ) - 2) - ((p : ℝ) - 3) * centered p)
        else term p * term q) =
      (∑ q ∈ primes.erase p, term p * term q) +
        weight p ^ 2 * (((p : ℝ) - 2) - ((p : ℝ) - 3) * centered p) := by
    rw [← Finset.sum_erase_add _ _ member, ite_eq_left (rfl : p = p)]
    congr 1
    apply Finset.sum_congr rfl
    intro q inside
    rw [ite_eq_right (Finset.ne_of_mem_erase inside).symm]
  have double := Finset.sum_congr rfl inner
  change constant ^ 2 + 2 * constant * (∑ p ∈ primes, term p) +
    (∑ p ∈ primes, ∑ q ∈ primes, if p = q then weight p ^ 2 * (((p : ℝ) - 2) - ((p : ℝ) - 3) * centered p)
      else term p * term q) = _
  rw [double, Finset.sum_add_distrib, Finset.mul_sum]
  have combine :
      (∑ p ∈ primes, 2 * constant * term p) +
        (∑ p ∈ primes, weight p ^ 2 * (((p : ℝ) - 2) - ((p : ℝ) - 3) * centered p)) =
      (∑ p ∈ primes, ((p : ℝ) - 2) * weight p ^ 2) +
        ∑ p ∈ primes, ordinarySquareLinear constant (weight p) p * centered p := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    dsimp [term, ordinarySquareLinear]
    ring
  unfold ordinarySquarePrincipal
  change constant ^ 2 + (∑ p ∈ primes, 2 * constant * term p) +
    ((∑ p ∈ primes, ∑ q ∈ primes.erase p, term p * term q) +
      ∑ p ∈ primes, weight p ^ 2 * (((p : ℝ) - 2) - ((p : ℝ) - 3) * centered p)) =
    constant ^ 2 + (∑ p ∈ primes, ((p : ℝ) - 2) * weight p ^ 2) +
      (∑ p ∈ primes, ordinarySquareLinear constant (weight p) p * centered p) +
      ∑ p ∈ primes, ∑ q ∈ primes.erase p, term p * term q
  linarith only [combine]

theorem ordinarySquareLinear_nonneg {p : ℕ} {radius : ℝ} (primeLarge : 5 ≤ p)
    (inside : (p : ℝ) ≤ radius) :
    0 ≤ ordinarySquareLinear (1 - 1 / radius) (ordinarySquarePrimeWeight radius p) p := by
  have big : (5 : ℝ) ≤ p := by exact_mod_cast primeLarge
  have radiusPositive : 0 < radius := by linarith only [big, inside]
  have primeDenominator : 0 < (p : ℝ) - 2 := by linarith only [big]
  have factor : 2 * (1 - 1 / radius) - ((p : ℝ) - 3) * ordinarySquarePrimeWeight radius p =
      1 + 1 / ((p : ℝ) - 2) + ((p : ℝ) - 5) / radius := by
    unfold ordinarySquarePrimeWeight
    field_simp [primeDenominator.ne', radiusPositive.ne']
    ring
  have factored : ordinarySquareLinear (1 - 1 / radius) (ordinarySquarePrimeWeight radius p) p =
      ordinarySquarePrimeWeight radius p *
        (2 * (1 - 1 / radius) - ((p : ℝ) - 3) * ordinarySquarePrimeWeight radius p) := by
    unfold ordinarySquareLinear
    ring
  rw [factored, factor]
  exact mul_nonneg (ordinarySquarePrimeWeight_nonneg ((by decide : 2 < 5).trans_le primeLarge) inside)
    (add_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one primeDenominator.le))
      (div_nonneg (sub_nonneg.mpr big) radiusPositive.le))

theorem ordinarySquareLinear_box_le {p : ℕ} {constant upperConstant weight lowerWeight upperWeight : ℝ}
    (primeLarge : 3 ≤ p) (constantNonnegative : 0 ≤ constant) (constantUpper : constant ≤ upperConstant)
    (lowerNonnegative : 0 ≤ lowerWeight) (weightLower : lowerWeight ≤ weight) (weightUpper : weight ≤ upperWeight) :
    ordinarySquareLinear constant weight p ≤
      2 * upperConstant * upperWeight - ((p : ℝ) - 3) * lowerWeight ^ 2 := by
  have core : 2 * constant * weight ≤ 2 * upperConstant * upperWeight := by
    apply mul_le_mul _ weightUpper (lowerNonnegative.trans weightLower)
      (mul_nonneg (by norm_num) (constantNonnegative.trans constantUpper))
    exact mul_le_mul_of_nonneg_left constantUpper (by norm_num)
  have sq := pow_le_pow_left₀ lowerNonnegative weightLower 2
  have pReal : (3 : ℝ) ≤ p := by exact_mod_cast primeLarge
  have diagonal := mul_le_mul_of_nonneg_left sq (sub_nonneg.mpr pReal)
  exact sub_le_sub core diagonal

def ordinarySquareGrossMass (primes : Finset ℕ) (principal : ℝ) (linear weight : ℕ → ℝ) : ℝ :=
  principal + (∑ p ∈ primes, ((p : ℝ) - 2) * linear p) +
    ∑ p ∈ primes, ∑ q ∈ primes.erase p, ((p : ℝ) - 2) * ((q : ℝ) - 2) * weight p * weight q

def ordinarySquareGrossLog (primes : Finset ℕ) (linear weight : ℕ → ℝ) : ℝ :=
  (∑ p ∈ primes, ((p : ℝ) - 2) * linear p * Real.log (p : ℝ)) +
    ∑ p ∈ primes, ∑ q ∈ primes.erase p,
      ((p : ℝ) - 2) * ((q : ℝ) - 2) * weight p * weight q * (Real.log (p : ℝ) + Real.log (q : ℝ))

theorem ordinarySquareGrossMass_mono (primes : Finset ℕ) {principal upperPrincipal : ℝ}
    {linear upperLinear weight upperWeight : ℕ → ℝ} (principalOrder : principal ≤ upperPrincipal)
    (support : ∀ p ∈ primes, 3 ≤ p) (linearOrder : ∀ p ∈ primes, linear p ≤ upperLinear p)
    (weightNonnegative : ∀ p ∈ primes, 0 ≤ weight p) (weightOrder : ∀ p ∈ primes, weight p ≤ upperWeight p) :
    ordinarySquareGrossMass primes principal linear weight ≤
      ordinarySquareGrossMass primes upperPrincipal upperLinear upperWeight := by
  have coefficient (p : ℕ) (member : p ∈ primes) : 0 ≤ (p : ℝ) - 2 := by
    have three : (3 : ℝ) ≤ p := by exact_mod_cast support p member
    linarith only [three]
  unfold ordinarySquareGrossMass
  refine add_le_add (add_le_add principalOrder (Finset.sum_le_sum fun p member => ?_))
    (Finset.sum_le_sum fun p member => Finset.sum_le_sum fun q inside => ?_)
  · exact mul_le_mul_of_nonneg_left (linearOrder p member) (coefficient p member)
  · have qMember := Finset.mem_of_mem_erase inside
    exact mul_le_mul (mul_le_mul_of_nonneg_left (weightOrder p member)
      (mul_nonneg (coefficient p member) (coefficient q qMember))) (weightOrder q qMember)
      (weightNonnegative q qMember) (mul_nonneg (mul_nonneg (coefficient p member) (coefficient q qMember))
        ((weightNonnegative p member).trans (weightOrder p member)))

theorem ordinarySquareGrossLog_mono (primes : Finset ℕ) {linear upperLinear weight upperWeight : ℕ → ℝ}
    (support : ∀ p ∈ primes, 3 ≤ p) (linearOrder : ∀ p ∈ primes, linear p ≤ upperLinear p)
    (weightNonnegative : ∀ p ∈ primes, 0 ≤ weight p) (weightOrder : ∀ p ∈ primes, weight p ≤ upperWeight p) :
    ordinarySquareGrossLog primes linear weight ≤ ordinarySquareGrossLog primes upperLinear upperWeight := by
  have coefficient (p : ℕ) (member : p ∈ primes) : 0 ≤ (p : ℝ) - 2 := by
    have three : (3 : ℝ) ≤ p := by exact_mod_cast support p member
    linarith only [three]
  have logNonnegative (p : ℕ) (member : p ∈ primes) : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by decide : 1 ≤ 3).trans (support p member))
  unfold ordinarySquareGrossLog
  refine add_le_add (Finset.sum_le_sum fun p member => ?_)
    (Finset.sum_le_sum fun p member => Finset.sum_le_sum fun q inside => ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (linearOrder p member) (coefficient p member))
      (logNonnegative p member)
  · have qMember := Finset.mem_of_mem_erase inside
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (weightOrder p member)
      (mul_nonneg (coefficient p member) (coefficient q qMember))) (weightOrder q qMember)
      (weightNonnegative q qMember) (mul_nonneg (mul_nonneg (coefficient p member) (coefficient q qMember))
        ((weightNonnegative p member).trans (weightOrder p member))))
      (add_nonneg (logNonnegative p member) (logNonnegative q qMember))

/-- The actual expanded square's principal value and gross moments are
bounded by definite/possible coefficient endpoints on one marked band. -/
theorem ordinarySquareBox_gross (primes : Finset ℕ) {constant lowerConstant upperConstant : ℝ}
    {weight lowerWeight upperWeight : ℕ → ℝ} (support : ∀ p ∈ primes, 3 ≤ p)
    (lowerConstantPositive : 0 < lowerConstant) (constantLower : lowerConstant ≤ constant)
    (constantUpper : constant ≤ upperConstant)
    (lowerNonnegative : ∀ p ∈ primes, 0 ≤ lowerWeight p)
    (weightLower : ∀ p ∈ primes, lowerWeight p ≤ weight p)
    (weightUpper : ∀ p ∈ primes, weight p ≤ upperWeight p) :
    let normalizer := (constant + ∑ p ∈ primes, weight p) ^ 2
    let lowerNormalizer := (lowerConstant + ∑ p ∈ primes, lowerWeight p) ^ 2
    let principal := ordinarySquarePrincipal primes constant weight
    let upperPrincipal := ordinarySquarePrincipal primes upperConstant upperWeight
    let linear := fun p => ordinarySquareLinear constant (weight p) p
    let upperLinear := fun p => 2 * upperConstant * upperWeight p - ((p : ℝ) - 3) * lowerWeight p ^ 2
    0 < lowerNormalizer ∧ lowerNormalizer ≤ normalizer ∧ principal ≤ upperPrincipal ∧
      ordinarySquareGrossMass primes principal linear weight ≤
        ordinarySquareGrossMass primes upperPrincipal upperLinear upperWeight ∧
      ordinarySquareGrossLog primes linear weight ≤ ordinarySquareGrossLog primes upperLinear upperWeight := by
  dsimp only
  have lowerSumPositive : 0 < lowerConstant + ∑ p ∈ primes, lowerWeight p :=
    add_pos_of_pos_of_nonneg lowerConstantPositive (Finset.sum_nonneg lowerNonnegative)
  have constantNonnegative := (lowerConstantPositive.trans_le constantLower).le
  have nonnegative (p : ℕ) (member : p ∈ primes) := (lowerNonnegative p member).trans (weightLower p member)
  have principalOrder : ordinarySquarePrincipal primes constant weight ≤
      ordinarySquarePrincipal primes upperConstant upperWeight := by
    unfold ordinarySquarePrincipal
    refine add_le_add (pow_le_pow_left₀ constantNonnegative constantUpper 2) (Finset.sum_le_sum fun p member => ?_)
    have three : (3 : ℝ) ≤ p := by exact_mod_cast support p member
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nonnegative p member) (weightUpper p member) 2)
      (by linarith only [three])
  have linearOrder (p : ℕ) (member : p ∈ primes) : ordinarySquareLinear constant (weight p) p ≤
      2 * upperConstant * upperWeight p - ((p : ℝ) - 3) * lowerWeight p ^ 2 :=
    ordinarySquareLinear_box_le (support p member) constantNonnegative constantUpper
      (lowerNonnegative p member) (weightLower p member) (weightUpper p member)
  exact ⟨sq_pos_of_pos lowerSumPositive,
    pow_le_pow_left₀ lowerSumPositive.le (add_le_add constantLower (Finset.sum_le_sum weightLower)) 2,
    principalOrder, ordinarySquareGrossMass_mono primes principalOrder support linearOrder nonnegative weightUpper,
    ordinarySquareGrossLog_mono primes support linearOrder nonnegative weightUpper⟩

def ordinaryBandWeight (supported : Finset ℕ) (reciprocalRadius : ℝ) (p : ℕ) : ℝ :=
  if p ∈ supported then 1 / ((p : ℝ) - 2) - reciprocalRadius else 0

/-- A definite generator appears throughout the physical band. A possible
generator contributes its upper weight even at points where it is inactive. -/
theorem ordinaryBandWeight_bounds (definite actual possible : Finset ℕ)
    {first physical last : ℝ} (radiusLower : first ≤ physical) (radiusUpper : physical ≤ last)
    (certain : definite ⊆ actual) (maybe : actual ⊆ possible)
    (definiteInside : ∀ p ∈ definite, last ≤ 1 / ((p : ℝ) - 2))
    (actualInside : ∀ p ∈ actual, physical ≤ 1 / ((p : ℝ) - 2))
    (possibleInside : ∀ p ∈ possible, first ≤ 1 / ((p : ℝ) - 2)) :
    ∀ p ∈ possible, 0 ≤ ordinaryBandWeight definite last p ∧
      ordinaryBandWeight definite last p ≤ ordinaryBandWeight actual physical p ∧
      ordinaryBandWeight actual physical p ≤ ordinaryBandWeight possible first p := by
  intro p pPossible
  unfold ordinaryBandWeight
  rw [ite_eq_left pPossible]
  by_cases pDefinite : p ∈ definite
  · rw [ite_eq_left pDefinite, ite_eq_left (certain pDefinite)]
    exact ⟨sub_nonneg.mpr (definiteInside p pDefinite), sub_le_sub_left radiusUpper _, sub_le_sub_left radiusLower _⟩
  · rw [ite_eq_right pDefinite]
    by_cases pActual : p ∈ actual
    · rw [ite_eq_left pActual]
      exact ⟨le_rfl, sub_nonneg.mpr (actualInside p pActual), sub_le_sub_left radiusLower _⟩
    · rw [ite_eq_right pActual]
      exact ⟨le_rfl, le_rfl, sub_nonneg.mpr (possibleInside p pPossible)⟩

/-- Exact finite aggregation used after checking the prime census and the
directed reciprocal sum of a marked band. -/
theorem ordinaryHighBand_aggregate (marks : Finset ℕ) (principal spectral : ℕ → ℝ)
    {principalRate spectralRate harmonic : ℝ} {count : ℕ}
    (principalRateNonnegative : 0 ≤ principalRate) (spectralRateNonnegative : 0 ≤ spectralRate)
    (principalBound : ∀ q ∈ marks, principal q ≤ principalRate * (1 / ((q : ℝ) - 1)))
    (spectralBound : ∀ q ∈ marks, spectral q ≤ spectralRate)
    (reciprocalBound : (∑ q ∈ marks, (1 : ℝ) / ((q : ℝ) - 1)) ≤ harmonic)
    (countBound : marks.card ≤ count) :
    (∑ q ∈ marks, principal q) ≤ principalRate * harmonic ∧
      (∑ q ∈ marks, spectral q) ≤ (count : ℝ) * spectralRate := by
  constructor
  · calc
      _ ≤ ∑ q ∈ marks, principalRate * (1 / ((q : ℝ) - 1)) := Finset.sum_le_sum principalBound
      _ = _ := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left reciprocalBound principalRateNonnegative
  · calc
      _ ≤ ∑ q ∈ marks, spectralRate := Finset.sum_le_sum spectralBound
      _ = (marks.card : ℝ) * spectralRate := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast countBound) spectralRateNonnegative

#print axioms ordinaryMarkedSquare_coefficients
#print axioms ordinarySquareLinear_nonneg
#print axioms ordinarySquareLinear_box_le
#print axioms ordinarySquareBox_gross
#print axioms ordinaryBandWeight_bounds
#print axioms ordinaryHighBand_aggregate

end

end UnifiedSievePilot
