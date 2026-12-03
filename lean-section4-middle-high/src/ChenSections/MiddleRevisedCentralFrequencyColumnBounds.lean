import ChenSections.MiddleRevisedCentralFrequencyDeletion
import ChenSections.MiddleRevisedCentralFrequencyPoissonSlope
import ChenSections.MiddleRevisedCentralFrequencyFrozen

namespace ChenSections.MiddleRevised

open Real Finset Section4Spectrum Zeta23 Zeta23.ThmE

noncomputable section

local instance {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

def commonFrequencyTrivialZeroFee (area left : ℝ) : ℝ :=
  area * exp (-left / 2) / (1 - exp (-2 * left))

theorem commonFrequency_trivialZeroFee_le_frozen {left frozen area cap : ℝ}
    (frozenPositive : 0 < frozen) (leftOrdered : frozen ≤ left)
    (areaNonnegative : 0 ≤ area) (areaUpper : area ≤ cap) :
    commonFrequencyTrivialZeroFee area left ≤ commonFrequencyTrivialZeroFee cap frozen := by
  have denominatorPositive : 0 < 1 - exp (-2 * frozen) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have expCompare : exp (-left / 2) ≤ exp (-frozen / 2) := exp_le_exp.mpr (by linarith)
  have denominatorOrdered : 1 - exp (-2 * frozen) ≤ 1 - exp (-2 * left) :=
    sub_le_sub_left (exp_le_exp.mpr (by linarith)) 1
  unfold commonFrequencyTrivialZeroFee
  calc
    _ ≤ (cap * exp (-frozen / 2)) / (1 - exp (-2 * left)) := div_le_div_of_nonneg_right
      (mul_le_mul areaUpper expCompare (exp_pos _).le (areaNonnegative.trans areaUpper))
      (denominatorPositive.le.trans denominatorOrdered)
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (areaNonnegative.trans areaUpper) (exp_pos _).le)
      denominatorPositive denominatorOrdered

def commonFrequencyDeletedPrimeFee (left length : ℝ) : ℝ :=
  (exp (-left / 2) / left) * (2 * length + log 105)

theorem commonFrequency_deletedPrimeFee_le_frozen {anchor length slope shift : ℝ}
    (anchorNonnegative : 0 ≤ anchor) (ordered : anchor ≤ length) (slopePositive : 0 < slope)
    (shiftNonnegative : 0 ≤ shift) (leftPositive : 0 < slope * anchor - shift) :
    commonFrequencyDeletedPrimeFee (slope * length - shift) length ≤
      commonFrequencyDeletedPrimeFee (slope * anchor - shift) anchor := by
  have leftOrdered : slope * anchor - shift ≤ slope * length - shift :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left ordered slopePositive.le) _
  have lengthLeftPositive := leftPositive.trans_le leftOrdered
  have lengthNonnegative := anchorNonnegative.trans ordered
  have logNonnegative : 0 ≤ log (105 : ℝ) := log_nonneg (by norm_num)
  have ratioOrdered : (2 * length + log 105) / (slope * length - shift) ≤
      (2 * anchor + log 105) / (slope * anchor - shift) := by
    apply (div_le_div_iff₀ lengthLeftPositive leftPositive).mpr
    have coefficientNonnegative : 0 ≤ 2 * shift + slope * log 105 := by positivity
    nlinarith only [mul_nonneg (sub_nonneg.mpr ordered) coefficientNonnegative]
  have exponentialOrdered : exp (-(slope * length - shift) / 2) ≤
      exp (-(slope * anchor - shift) / 2) := exp_le_exp.mpr (by linarith)
  calc
    _ = exp (-(slope * length - shift) / 2) * ((2 * length + log 105) / (slope * length - shift)) := by
      unfold commonFrequencyDeletedPrimeFee
      ring
    _ ≤ exp (-(slope * anchor - shift) / 2) * ((2 * anchor + log 105) / (slope * anchor - shift)) :=
      mul_le_mul exponentialOrdered ratioOrdered
        (div_nonneg (add_nonneg (mul_nonneg (by norm_num) lengthNonnegative) logNonnegative) lengthLeftPositive.le)
        (exp_pos _).le
    _ = _ := by unfold commonFrequencyDeletedPrimeFee; ring

theorem commonFrequency_longWindowAreaCap_nonneg (window : Window) : 0 ≤ longWindowAreaCap window :=
  (norm_nonneg (window.transform 0)).trans ((window.transform_area 0).trans (area_le_longWindowAreaCap window))

/-- The actual pruned column has a primitive zero envelope with the trivial,
prime-power and excluded-prime charges all explicit. -/
theorem commonFrequency_prunedPrimeColumn_zeroEnvelope_le [GeneralizedRiemannHypothesis]
    (window : Window) {q N excluded : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (conductor : 1 < χ.conductor) (NPositive : 0 < N) (excludedPositive : 0 < excluded)
    (leftLower : 8 ≤ window.left) (cutoff : window.right ≤ log (N : ℝ)) {Cstar : ℝ} {E : ℝ → ℝ}
    (chargeUpper : commonFrequencyTrivialZeroFee (longWindowAreaCap window) window.left + window.primePowerFee +
      (exp (-window.left / 2) / window.left) * log ((q * excluded : ℕ) : ℝ) ≤ Cstar)
    (envelopeUpper : ∀ x, longWindowTransformEnvelope window x ≤ E x)
    (envelopeEven : Function.Even E) (height : ℝ) :
    ENNReal.ofReal ‖commonFrequencyPrunedPrimeColumn window χ N excluded height‖ ≤
      ENNReal.ofReal Cstar + dirichletZeroEnvelope conductor χ.primitiveCharacter_isPrimitive E height := by
  let zeros := LZeros (LSeam_of conductor χ.primitiveCharacter_isPrimitive)
  let trivial := commonFrequencyTrivialZeroFee (longWindowAreaCap window) window.left
  let deletion := (exp (-window.left / 2) / window.left) * log ((q * excluded : ℕ) : ℝ)
  have deletionBound := commonFrequency_prunedPrimeColumn_primitive_le window χ N excludedPositive
    window.positive le_rfl height
  have powerBound := (window.prime_difference χ.primitiveCharacter N height).trans (window.prime_power_fee N leftLower)
  have reversePowerBound : ‖window.primeColumn χ.primitiveCharacter N height -
      window.mangoldtColumn χ.primitiveCharacter N height‖ ≤ window.primePowerFee := by
    rw [norm_sub_rev]
    exact powerBound
  have spectral := mangoldt_bound_longWindowAreaCap window χ.primitiveCharacter conductor
    χ.primitiveCharacter_isPrimitive height NPositive cutoff
  have realBound : ‖commonFrequencyPrunedPrimeColumn window χ N excluded height‖ ≤
      Cstar + ∑' ρ : zeros.carrier, (zeros.mult ρ : ℝ) * ‖window.transform (-(height - ρ.val.im))‖ := by
    calc
      _ ≤ ‖commonFrequencyPrunedPrimeColumn window χ N excluded height -
          window.primeColumn χ.primitiveCharacter N height‖ + ‖window.primeColumn χ.primitiveCharacter N height‖ := by
        simpa only [sub_add_cancel] using (norm_add_le
          (commonFrequencyPrunedPrimeColumn window χ N excluded height - window.primeColumn χ.primitiveCharacter N height)
          (window.primeColumn χ.primitiveCharacter N height))
      _ ≤ deletion + ‖window.primeColumn χ.primitiveCharacter N height‖ := add_le_add deletionBound le_rfl
      _ ≤ deletion + (window.primePowerFee + ‖window.mangoldtColumn χ.primitiveCharacter N height‖) := by
        apply add_le_add_right
        calc
          _ ≤ ‖window.primeColumn χ.primitiveCharacter N height - window.mangoldtColumn χ.primitiveCharacter N height‖ +
              ‖window.mangoldtColumn χ.primitiveCharacter N height‖ := by
            simpa only [sub_add_cancel] using (norm_add_le
              (window.primeColumn χ.primitiveCharacter N height - window.mangoldtColumn χ.primitiveCharacter N height)
              (window.mangoldtColumn χ.primitiveCharacter N height))
          _ ≤ _ := add_le_add reversePowerBound le_rfl
      _ ≤ deletion + (window.primePowerFee +
          ((∑' ρ : zeros.carrier, (zeros.mult ρ : ℝ) * ‖window.transform (ρ.val.im - height)‖) + trivial)) :=
        add_le_add le_rfl (add_le_add le_rfl spectral)
      _ ≤ _ := by
        simp only [neg_sub]
        change trivial + window.primePowerFee + deletion ≤ Cstar at chargeUpper
        linarith only [chargeUpper]
  have deletionNonnegative : 0 ≤ deletion := by
    unfold deletion
    exact mul_nonneg (by positivity [window.positive])
      (log_nonneg (by exact_mod_cast Nat.mul_pos (NeZero.pos q) excludedPositive))
  have trivialNonnegative : 0 ≤ trivial := by
    unfold trivial commonFrequencyTrivialZeroFee
    exact div_nonneg (mul_nonneg (commonFrequency_longWindowAreaCap_nonneg window) (exp_pos _).le)
      (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith [window.positive])))
  have chargeNonnegative : 0 ≤ Cstar := (add_nonneg (add_nonneg trivialNonnegative
    ((norm_nonneg _).trans powerBound)) deletionNonnegative).trans chargeUpper
  have majorant := ofReal_le_dirichlet_zeroColumn conductor χ.primitiveCharacter_isPrimitive
    (E := fun x => ‖window.transform (-x)‖) (fun _ => norm_nonneg _) chargeNonnegative realBound
  refine majorant.trans (add_le_add le_rfl ?_)
  unfold dirichletZeroEnvelope
  refine ENNReal.tsum_le_tsum fun ρ => mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
  exact (transform_le_longWindowTransformEnvelope window _).trans
    ((envelopeUpper _).trans_eq (envelopeEven _))

#print axioms commonFrequency_prunedPrimeColumn_zeroEnvelope_le

end

end ChenSections.MiddleRevised
