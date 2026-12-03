import ChenSections.MiddleRevisedCentralSelbergG7ErrorHead
import ChenSections.Section4SpectralPowerIntegral

namespace ChenSections.MiddleRevised

open Finset Real

noncomputable section

private theorem tail_prime_rpow_le {primes : Finset ℕ}
    (facts : ∀ p ∈ primes, Nat.Prime p ∧ 179 < p) {power : ℝ} (powerLower : 1 < power) :
    (∑ p ∈ primes, (p : ℝ) ^ (-power)) ≤
      8 * (180 : ℝ) ^ (-power) * (1 + 6 / (power - 1)) := by
  classical
  let blocks := primes.image (fun p => p / 30)
  let units := (range 30).filter (fun r : ℕ => r.Coprime 30)
  let encode (p : ℕ) := (p / 30, p % 30)
  have eight : units.card = 8 := by decide
  have minBlock (p : ℕ) (member : p ∈ primes) : 6 ≤ p / 30 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (30 : ℕ))).mpr (facts p member).2
  have minBlocks (block : ℕ) (member : block ∈ blocks) : 6 ≤ block := by
    obtain ⟨p, origin, rfl⟩ := mem_image.mp member
    exact minBlock p origin
  have injection : Set.InjOn encode primes := by
    intro first _ second _ same
    have sameBlock : first / 30 = second / 30 := congrArg Prod.fst same
    have sameResidue : first % 30 = second % 30 := congrArg Prod.snd same
    calc
      first = first % 30 + 30 * (first / 30) := (Nat.mod_add_div first 30).symm
      _ = second % 30 + 30 * (second / 30) := by rw [sameBlock, sameResidue]
      _ = second := Nat.mod_add_div second 30
  have included : primes.image encode ⊆ blocks ×ˢ units := by
    intro pair member
    obtain ⟨p, pMember, rfl⟩ := mem_image.mp member
    obtain ⟨prime, above⟩ := facts p pMember
    have primeUnit : p.Coprime 30 := by
      apply prime.coprime_iff_not_dvd.mpr
      intro divides
      have upper := Nat.le_of_dvd (by decide : 0 < (30 : ℕ)) divides
      omega
    have residueUnit : (p % 30).Coprime 30 := by
      have reversed := primeUnit.symm
      change Nat.gcd 30 p = 1 at reversed
      rw [Nat.gcd_rec] at reversed
      exact reversed
    exact mem_product.mpr ⟨mem_image.mpr ⟨p, pMember, rfl⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), residueUnit⟩⟩
  have pointwise (p : ℕ) (member : p ∈ primes) :
      (p : ℝ) ^ (-power) ≤ (30 : ℝ) ^ (-power) * ((p / 30 : ℕ) : ℝ) ^ (-power) := by
    have blockPositive : (0 : ℝ) < ((p / 30 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p / 30 from
      (by decide : 0 < (6 : ℕ)).trans_le (minBlock p member))
    have productBound : (30 : ℝ) * ((p / 30 : ℕ) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast Nat.mul_div_le p 30
    rw [← mul_rpow (by norm_num) blockPositive.le]
    exact rpow_le_rpow_of_nonpos (mul_pos (by norm_num) blockPositive) productBound (by linarith)
  calc
    _ ≤ ∑ p ∈ primes, (30 : ℝ) ^ (-power) * ((p / 30 : ℕ) : ℝ) ^ (-power) :=
      sum_le_sum pointwise
    _ = ∑ pair ∈ primes.image encode, (30 : ℝ) ^ (-power) * (pair.1 : ℝ) ^ (-power) := by
      rw [sum_image injection]
    _ ≤ ∑ pair ∈ blocks ×ˢ units, (30 : ℝ) ^ (-power) * (pair.1 : ℝ) ^ (-power) :=
      sum_le_sum_of_subset_of_nonneg included (fun _ _ _ => by positivity)
    _ = 8 * (30 : ℝ) ^ (-power) * (∑ block ∈ blocks, (block : ℝ) ^ (-power)) := by
      rw [sum_product]
      simp only [sum_const, nsmul_eq_mul, eight, Nat.cast_ofNat, mul_assoc, mul_sum]
    _ ≤ 8 * (30 : ℝ) ^ (-power) * ((6 : ℝ) ^ (-power) + (6 : ℝ) ^ (1 - power) / (power - 1)) :=
      mul_le_mul_of_nonneg_left
        (ChenSections.Section4Spectrum.power_tail_at power 6 powerLower (by norm_num) blocks
          (fun block member => by exact_mod_cast minBlocks block member)) (by positivity)
    _ = _ := by
      have shifted : (6 : ℝ) ^ (1 - power) = 6 * (6 : ℝ) ^ (-power) := by
        rw [sub_eq_add_neg, rpow_add (by norm_num : 0 < (6 : ℝ)), rpow_one]
      rw [shifted, show (180 : ℝ) = 30 * 6 by norm_num, mul_rpow (by norm_num) (by norm_num)]
      ring

private theorem root180_lower : (2.825 : ℝ) ≤ (180 : ℝ) ^ (1 / 5 : ℝ) := by
  have identity : ((180 : ℝ) ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = 180 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num : 0 ≤ (180 : ℝ))]
    norm_num
  apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 2.825)
    (rpow_nonneg (by norm_num : (0 : ℝ) ≤ 180) (1 / 5)) (by decide : (5 : ℕ) ≠ 0)).mp
  rw [identity]
  norm_num

private theorem tailPrimeBounds {primes : Finset ℕ} (facts : ∀ p ∈ primes, Nat.Prime p ∧ 179 < p) :
    (∑ p ∈ primes, (p : ℝ) ^ (- (8 / 5) : ℝ)) ≤ (22 / 45) / (2.825 : ℝ)^3 ∧
      (∑ p ∈ primes, (p : ℝ) ^ (- (6 / 5) : ℝ)) ≤ (62 / 45) / (2.825 : ℝ) := by
  have shifted (power : ℝ) : (180 : ℝ) ^ (-power) = (180 : ℝ) ^ (1 - power) / 180 := by
    rw [sub_eq_add_neg, rpow_add (by norm_num : 0 < (180 : ℝ)), rpow_one]
    ring
  have first := tail_prime_rpow_le facts (show 1 < (8 / 5 : ℝ) by norm_num)
  have second := tail_prime_rpow_le facts (show 1 < (6 / 5 : ℝ) by norm_num)
  have cubePower : (180 : ℝ) ^ (1 - (8 / 5 : ℝ)) = (((180 : ℝ) ^ (1 / 5 : ℝ)) ^ (3 : ℕ))⁻¹ := by
    rw [show (1 - (8 / 5 : ℝ)) = -((1 / 5 : ℝ) * ((3 : ℕ) : ℝ)) by norm_num, rpow_neg (by norm_num),
      rpow_mul (by norm_num : 0 ≤ (180 : ℝ)), rpow_natCast]
  have linearPower : (180 : ℝ) ^ (1 - (6 / 5 : ℝ)) = ((180 : ℝ) ^ (1 / 5 : ℝ))⁻¹ := by
    rw [show (1 - (6 / 5 : ℝ)) = -(1 / 5 : ℝ) by norm_num, rpow_neg (by norm_num)]
  have inverseCube : (((180 : ℝ) ^ (1 / 5 : ℝ)) ^ (3 : ℕ))⁻¹ ≤ ((2.825 : ℝ)^3)⁻¹ :=
    inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) root180_lower 3)
  have inverseLinear : ((180 : ℝ) ^ (1 / 5 : ℝ))⁻¹ ≤ (2.825 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) root180_lower
  constructor
  · refine first.trans ?_
    rw [shifted, cubePower]
    convert mul_le_mul_of_nonneg_left inverseCube (by norm_num : (0 : ℝ) ≤ 22 / 45) using 1 <;> ring
  · refine second.trans ?_
    rw [shifted, linearPower]
    convert mul_le_mul_of_nonneg_left inverseLinear (by norm_num : (0 : ℝ) ≤ 62 / 45) using 1 <;> ring

private theorem errorTailTerm_le {p : ℕ} (above : 179 < p) :
    upperSwitchSelbergG7ErrorTerm p ≤
      (179 / 177) * (2 * (p : ℝ) ^ (- (8 / 5) : ℝ) + (p : ℝ) ^ (- (6 / 5) : ℝ)) := by
  have castLower : (179 : ℝ) < p := by exact_mod_cast above
  have positive : (0 : ℝ) < p := by linarith
  have denominatorPositive : 0 < (p : ℝ) - 2 := by linarith
  have ratio : (p : ℝ) / ((p : ℝ) - 2) ≤ 179 / 177 := by
    apply (div_le_div_iff₀ denominatorPositive (by norm_num)).mpr
    linarith
  have first : (p : ℝ) ^ (2 / 5 : ℝ) = (p : ℝ)^2 * (p : ℝ) ^ (- (8 / 5) : ℝ) := by
    rw [← rpow_natCast, ← rpow_add positive]
    norm_num
  have second : (p : ℝ) ^ (4 / 5 : ℝ) = (p : ℝ)^2 * (p : ℝ) ^ (- (6 / 5) : ℝ) := by
    rw [← rpow_natCast, ← rpow_add positive]
    norm_num
  have factor :
      upperSwitchSelbergG7ErrorTerm p =
        ((p : ℝ) / ((p : ℝ) - 2)) *
          (2 * (p : ℝ) ^ (- (8 / 5) : ℝ) + (p : ℝ) ^ (- (6 / 5) : ℝ)) := by
    rw [upperSwitchSelbergG7ErrorTerm, first, second]
    field_simp [positive.ne', denominatorPositive.ne']
  rw [factor]
  exact mul_le_mul_of_nonneg_right ratio (by positivity)

/-- The tail error uses the eight reduced residues modulo 30 and an integral bound. -/
theorem upperSwitchSelbergG7_errorTail_le {primes : Finset ℕ}
    (facts : ∀ p ∈ primes, Nat.Prime p ∧ 179 < p) :
    (∑ p ∈ primes, upperSwitchSelbergG7ErrorTerm p) ≤ 0.537080 := by
  obtain ⟨first, second⟩ := tailPrimeBounds facts
  calc
    _ ≤ ∑ p ∈ primes, (179 / 177) *
        (2 * (p : ℝ) ^ (- (8 / 5) : ℝ) + (p : ℝ) ^ (- (6 / 5) : ℝ)) :=
      sum_le_sum fun p member => errorTailTerm_le (facts p member).2
    _ = (179 / 177) * (2 * (∑ p ∈ primes, (p : ℝ) ^ (- (8 / 5) : ℝ)) +
        ∑ p ∈ primes, (p : ℝ) ^ (- (6 / 5) : ℝ)) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum]
    _ ≤ (179 / 177) * (2 * ((22 / 45) / (2.825 : ℝ)^3) + (62 / 45) / (2.825 : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left first (by norm_num)) second)
        (by norm_num)
    _ ≤ _ := by norm_num

/-- The absolute Euler correction product is bounded uniformly in the cutoff. -/
theorem upperSwitchSelbergG7_errorProduct_le (level : ℝ) :
    (∏ p ∈ upperSwitchSelbergG7PrimeSupport level, (1 + upperSwitchSelbergG7ErrorTerm p)) ≤
      exp 1.18 := by
  classical
  let primes := upperSwitchSelbergG7PrimeSupport level
  have nonnegative (p : ℕ) (member : p ∈ primes) : 0 ≤ upperSwitchSelbergG7ErrorTerm p :=
    upperSwitchSelbergG7ErrorTerm_nonneg (mem_upperSwitchSelbergG7PrimeSupport.mp member).2.1
  have headIncluded : primes.filter (· ≤ 179) ⊆ upperSwitchSelbergG7ErrorHeadPrimes := by
    intro p member
    obtain ⟨inPrimes, below⟩ := mem_filter.mp member
    obtain ⟨prime, above, _⟩ := mem_upperSwitchSelbergG7PrimeSupport.mp inPrimes
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨above, below⟩, prime⟩
  have headBound := (sum_le_sum_of_subset_of_nonneg
      (f := upperSwitchSelbergG7ErrorTerm) headIncluded (fun p member _ =>
        upperSwitchSelbergG7ErrorTerm_nonneg (mem_Icc.mp (mem_filter.mp member).1).1)).trans
    upperSwitchSelbergG7_errorHead_le
  have tailBound := upperSwitchSelbergG7_errorTail_le
    (primes := primes.filter (fun p => ¬ p ≤ 179))
    (fun p member => ⟨(mem_upperSwitchSelbergG7PrimeSupport.mp (mem_filter.mp member).1).1,
      lt_of_not_ge (mem_filter.mp member).2⟩)
  have summed : (∑ p ∈ primes, upperSwitchSelbergG7ErrorTerm p) ≤ 1.18 := by
    rw [← sum_filter_add_sum_filter_not primes (· ≤ 179) upperSwitchSelbergG7ErrorTerm]
    linarith only [headBound, tailBound]
  have localPositive (p : ℕ) (member : p ∈ primes) : 0 < 1 + upperSwitchSelbergG7ErrorTerm p :=
    add_pos_of_pos_of_nonneg zero_lt_one (nonnegative p member)
  change (∏ p ∈ primes, (1 + upperSwitchSelbergG7ErrorTerm p)) ≤ exp 1.18
  rw [← exp_log (prod_pos localPositive)]
  apply exp_le_exp.mpr
  rw [log_prod fun p member => (localPositive p member).ne']
  refine (sum_le_sum fun p member => ?_).trans summed
  have bound := log_le_sub_one_of_pos (localPositive p member)
  linarith only [bound]

#print axioms upperSwitchSelbergG7_errorTail_le
#print axioms upperSwitchSelbergG7_errorProduct_le

/-- The same reduced-residue bound at exponent two controls the conductor Euler density. -/
theorem upperSwitchSelberg_inverseProduct_tail_le {primes : Finset ℕ}
    (facts : ∀ p ∈ primes, p.Prime ∧ 179 < p) :
    (∑ p ∈ primes, 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 0.001748 := by
  have negativeTwo {x : ℝ} (nonneg : 0 ≤ x) : x ^ (-(2 : ℝ)) = (x ^ (2 : ℕ))⁻¹ := by
    rw [rpow_neg nonneg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have pointwise (p : ℕ) (member : p ∈ primes) :
      1 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ (179 / 177) * (p : ℝ) ^ (-(2 : ℝ)) := by
    have above : (179 : ℝ) < p := by exact_mod_cast (facts p member).2
    have positive : 0 < (p : ℝ) := by linarith only [above]
    have denom : 0 < (p : ℝ) - 2 := by linarith only [above]
    have ratio : (p : ℝ) / ((p : ℝ) - 2) ≤ 179 / 177 :=
      (div_le_div_iff₀ denom (by norm_num)).mpr (by linarith only [above])
    rw [negativeTwo positive.le]
    calc
      _ = ((p : ℝ) / ((p : ℝ) - 2)) * (((p : ℝ) ^ 2)⁻¹) := by field_simp [positive.ne', denom.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right ratio (by positivity)
  calc
    _ ≤ ∑ p ∈ primes, (179 / 177) * (p : ℝ) ^ (-(2 : ℝ)) := sum_le_sum pointwise
    _ ≤ (179 / 177) * (8 * (180 : ℝ) ^ (-(2 : ℝ)) * (1 + 6 / (2 - 1))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (tail_prime_rpow_le facts (power := 2) (by norm_num)) (by norm_num)
    _ ≤ _ := by rw [negativeTwo (by norm_num)]; norm_num

#print axioms upperSwitchSelberg_inverseProduct_tail_le

end

end ChenSections.MiddleRevised
