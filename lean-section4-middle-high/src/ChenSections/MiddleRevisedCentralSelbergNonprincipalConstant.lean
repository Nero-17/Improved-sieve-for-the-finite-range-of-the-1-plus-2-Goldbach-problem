import ChenSections.MiddleRevisedCentralSelbergNormalizer

namespace ChenSections.MiddleRevised

open Finset Real

noncomputable section

set_option maxRecDepth 4096 in
private theorem twinProduct102_le : UpperProduct.finiteTwinProduct 102 ≤ 0.6614 := by
  have finite : UpperProduct.oddPrimesBelow 102 = ((range 102).filter fun p => p.Prime ∧ 2 < p) := by
    ext p
    simp only [UpperProduct.oddPrimesBelow, mem_filter, UpperProduct.mem_primesBelow, mem_range]
    norm_cast
    tauto
  have primes : ((range 102).filter fun p => p.Prime ∧ 2 < p) =
      {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101} :=
    by decide +kernel
  rw [UpperProduct.finiteTwinProduct, finite, primes]
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton]
  norm_num [UpperProduct.twinFactor]

/-- The first twenty-five odd primes suffice for the R009 nonprincipal
normalization constant. -/
theorem upperSwitchSelbergNonprincipalConstant_le :
    (1536 / 5) * exp eulerMascheroniConstant * UpperProduct.infiniteTwinProduct ≤ 362 := by
  have twinPositive : 0 < UpperProduct.infiniteTwinProduct := Manuscript.oddPrime_product_pos
  have finiteDominates := (one_le_div twinPositive).mp (UpperProduct.twinProduct_ratio 102 (by norm_num)).1
  have twinBound := finiteDominates.trans twinProduct102_le
  calc
    _ ≤ (1536 / 5 : ℝ) * (1.78108 * 0.6614) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul EulerGamma.exp_gamma_bounds.2.le twinBound
        twinPositive.le (by norm_num)) (by norm_num)
    _ ≤ 362 := by norm_num

#print axioms upperSwitchSelbergNonprincipalConstant_le

end

end ChenSections.MiddleRevised
