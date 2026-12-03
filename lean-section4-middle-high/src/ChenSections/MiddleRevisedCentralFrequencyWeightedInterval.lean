import ChenSections.MiddleRevisedCentralFrequencyActualWeight
import ChenSections.MiddleRevisedCentralFrequencyHighMassBounds
import ChenSections.MiddleRevisedCentralFrequencyLowTriples
import ChenSections.SharedWindowsPrimeProduct
import ChenSections.SectionFour.Directed

namespace ChenSections.MiddleRevised

open Finset Real ChenSections.SectionFour.Directed
open scoped Classical

noncomputable section

private theorem commonFrequency_interval_error_cost : (1.4 : ℝ) * 232 * (106 / 35) * exp (1 / 9) ≤ 1100 := by
  let enclosure := logRational (1.118 : ℚ)
  have valid : enclosure.valid = true := by decide +kernel
  have lower := ((Rat.cast_le (K := ℝ)).mpr (show (1 / 9 : ℚ) ≤ enclosure.lo by decide +kernel)).trans
    (enclosure.sound valid).1
  have exponential : exp (1 / 9 : ℝ) ≤ 1.118 := by
    rw [← exp_log (by norm_num : (0 : ℝ) < 1.118)]
    exact exp_le_exp.mpr (by simpa using lower)
  exact (mul_le_mul_of_nonneg_left exponential (by norm_num)).trans (by norm_num)

/-- The manuscript's uniform interval estimate for its actual squarefree Selberg coefficient. -/
theorem commonFrequency_weighted_tail_interval_le {N : ℕ} {lower upper R : ℝ} (positive : 0 < N)
    (lowerNonneg : 0 ≤ lower) (ordered : lower ≤ upper) (RPos : 0 < R) :
    let W := commonFrequencyTailWeight (upperSwitchSelbergLargeCorrection N 7) (log (N : ℝ))
    W * (∑ n ∈ (upperSwitchSelbergIndices N R).filter (fun n : ℕ => lower < (n : ℝ) ∧ (n : ℝ) ≤ upper),
      commonFrequencySelbergC n) ≤ 0.237 * (upper - lower) + 1100 * commonFrequencyHarmonicUpper R := by
  intro W
  let primes := upperSwitchSelbergG7PrimeSupport R
  let points := (upperSwitchSelbergIndices N R).filter (fun n : ℕ => lower < (n : ℝ) ∧ (n : ℝ) ≤ upper)
  let localWeight (p : ℕ) : ℝ := 1 / ((p : ℝ) - 2)
  let divisor (selected : Finset ℕ) := ∏ p ∈ selected, p
  let factors := primes.powerset.filter (fun selected : Finset ℕ => (divisor selected : ℝ) ≤ R)
  let weight (selected : Finset ℕ) := ∏ p ∈ selected, localWeight p
  let multiples (selected : Finset ℕ) := points.filter (fun n => selected ⊆ n.primeFactors)
  let fee : ℝ := 1.4 * 232 * (106 / 35)
  have primeFacts (p : ℕ) (member : p ∈ primes) : p.Prime ∧ 7 < p := by
    obtain ⟨prime, above, _⟩ := mem_upperSwitchSelbergG7PrimeSupport.mp member
    exact ⟨prime, above⟩
  have weightNonneg (selected : Finset ℕ) (member : selected ∈ primes.powerset) : 0 ≤ weight selected := by
    apply Finset.prod_nonneg
    intro p pMem
    have above : (7 : ℝ) < p := by exact_mod_cast (primeFacts p (mem_powerset.mp member pMem)).2
    exact one_div_nonneg.mpr (by linarith only [above])
  have WPos : 0 < W := commonFrequency_tail_weight_pos (upperSwitchSelbergLargeCorrection_pos N 7)
  obtain ⟨WExp, WCap⟩ := commonFrequency_actual_tail_weight_bounds positive
  have expanded : (∑ n ∈ points, commonFrequencySelbergC n) =
      ∑ selected ∈ factors, weight selected * ((multiples selected).card : ℝ) := by
    have equality := commonFrequency_multiplicative_sum_eq (N := N) (level := R) points
      (Finset.filter_subset _ _) localWeight (fun _ => 1)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at equality
    calc
      _ = ∑ n ∈ points, ∏ p ∈ n.primeFactors, (1 + localWeight p) := by
        apply Finset.sum_congr rfl
        intro n member
        exact commonFrequency_selbergC_eq_product (Finset.mem_filter.mp member).1
      _ = _ := equality
  have each (selected : Finset ℕ) (member : selected ∈ factors) :
      W * ((multiples selected).card : ℝ) ≤ (8 / 35) * (upper - lower) / (divisor selected : ℝ) + fee := by
    have subset := mem_powerset.mp (mem_filter.mp member).1
    have divisorPos : 0 < divisor selected := Finset.prod_pos (fun p pm => (primeFacts p (subset pm)).1.pos)
    have realPos : 0 < (divisor selected : ℝ) := Nat.cast_pos.mpr divisorPos
    have support (n : ℕ) (member : n ∈ multiples selected) :
        n ∈ commonFrequencyCoprimeInterval lower upper ∧ n.Coprime N ∧ divisor selected ∣ n := by
      obtain ⟨inPoints, inFactors⟩ := Finset.mem_filter.mp member
      obtain ⟨indexed, above, below⟩ := Finset.mem_filter.mp inPoints
      obtain ⟨nPos, _, _, coprime⟩ := mem_upperSwitchSelbergIndices.mp indexed
      obtain ⟨head, tail⟩ := Nat.coprime_mul_iff_right.mp coprime
      exact ⟨mem_commonFrequencyCoprimeInterval.mpr ⟨nPos, above, below, head⟩, tail,
        commonFrequency_powerset_dvd inFactors⟩
    obtain ⟨injective, qSupport⟩ := commonFrequency_divisor_quotients divisorPos (multiples selected) support
    have count := Finset.card_le_card qSupport
    rw [Finset.card_image_of_injOn injective] at count
    have comparison := commonFrequency_tail_interval_card_le N (div_nonneg lowerNonneg realPos.le)
      (div_le_div_of_nonneg_right ordered realPos.le) WPos.le WCap WExp
    calc
      _ ≤ _ := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr count) WPos.le).trans comparison
      _ = _ := by unfold fee; ring
  have leading : (8 / 35) * (∑ selected ∈ factors, weight selected / (divisor selected : ℝ)) ≤ 0.237 := by
    have extend := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
      (fun selected : Finset ℕ => (divisor selected : ℝ) ≤ R) primes.powerset)
      (f := fun selected => weight selected / (divisor selected : ℝ))
      (fun selected member _ => div_nonneg (weightNonneg selected member) (Nat.cast_nonneg _))
    have euler : (∑ selected ∈ primes.powerset, weight selected / (divisor selected : ℝ)) =
        ∏ p ∈ primes, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro selected _
      dsimp only [weight, divisor]
      rw [Nat.cast_prod, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p _
      dsimp only [localWeight]
      rw [div_div, mul_comm ((p : ℝ) - 2)]
    rw [euler] at extend
    exact (mul_le_mul_of_nonneg_left extend (by norm_num)).trans (commonFrequency_euler_density_le primes primeFacts)
  have selectionMass : (∑ selected ∈ factors, weight selected) ≤ upperSwitchSelbergDenominator 1 R := by
    have selectedPrime (selected : Finset ℕ) (member : selected ∈ factors) (p : ℕ) (pMem : p ∈ selected) : p.Prime :=
      (primeFacts p (mem_powerset.mp (mem_filter.mp member).1 pMem)).1
    have injection : Set.InjOn divisor factors := by
      intro first firstMem second secondMem equal
      have equality := congrArg Nat.primeFactors equal
      change (∏ p ∈ first, p).primeFactors = (∏ p ∈ second, p).primeFactors at equality
      rwa [Nat.primeFactors_prod (selectedPrime first firstMem), Nat.primeFactors_prod (selectedPrime second secondMem)] at equality
    have inclusion : factors.image divisor ⊆ upperSwitchSelbergIndices 1 R := by
      intro n member
      obtain ⟨selected, inFactors, rfl⟩ := Finset.mem_image.mp member
      have pCoprime (p : ℕ) (pMem : p ∈ selected) : p.Coprime 210 :=
        (upperSwitchSelbergPrime_coprime210_iff (selectedPrime selected inFactors p pMem)).mpr
          (primeFacts p (mem_powerset.mp (mem_filter.mp inFactors).1 pMem)).2
      have coprime : (divisor selected).Coprime 210 :=
        (Nat.coprime_prod_right_iff.mpr (fun p pm => (pCoprime p pm).symm)).symm
      exact mem_upperSwitchSelbergIndices.mpr ⟨Finset.prod_pos (fun p pm => (selectedPrime selected inFactors p pm).pos),
        (mem_filter.mp inFactors).2, SharedWindows.squarefree_prime_product selected (selectedPrime selected inFactors),
        by simpa using coprime⟩
    unfold upperSwitchSelbergDenominator
    calc
      _ = ∑ n ∈ factors.image divisor, upperSwitchSelbergWeight n := by
        rw [Finset.sum_image injection]
        apply Finset.sum_congr rfl
        intro selected member
        dsimp only [divisor]
        rw [upperSwitchSelbergWeight, Nat.primeFactors_prod (selectedPrime selected member)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg inclusion (fun n _ _ => upperSwitchSelbergWeight_nonneg n)
  have harmonic := (commonFrequency_coprimeHarmonic_le_unrestricted 1 R).trans (commonFrequency_coprimeHarmonic_le RPos)
  have error : fee * (∑ selected ∈ factors, weight selected) ≤ 1100 * commonFrequencyHarmonicUpper R := by
    have denominator := selectionMass.trans (commonFrequency_selbergWeight_sum_le 1 RPos.le)
    have expPos := (Real.exp_pos (1 / 9)).le
    have feeNonneg : 0 ≤ fee := by unfold fee; norm_num
    calc
      _ ≤ fee * (exp (1 / 9) * commonFrequencyHarmonicUpper R) :=
        mul_le_mul_of_nonneg_left (denominator.trans (mul_le_mul_of_nonneg_left harmonic expPos)) feeNonneg
      _ = (fee * exp (1 / 9)) * commonFrequencyHarmonicUpper R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right commonFrequency_interval_error_cost
        ((commonFrequency_coprimeHarmonic_nonneg 1 R).trans harmonic)
  change W * (∑ n ∈ points, commonFrequencySelbergC n) ≤ _
  rw [expanded, Finset.mul_sum]
  calc
    _ ≤ ∑ selected ∈ factors, weight selected * ((8 / 35) * (upper - lower) / (divisor selected : ℝ) + fee) := by
      apply Finset.sum_le_sum
      intro selected member
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (each selected member) (weightNonneg selected (mem_filter.mp member).1)
    _ = (upper - lower) * ((8 / 35) * (∑ selected ∈ factors, weight selected / (divisor selected : ℝ))) +
        fee * (∑ selected ∈ factors, weight selected) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro selected _
      ring
    _ ≤ (upper - lower) * 0.237 + 1100 * commonFrequencyHarmonicUpper R :=
      add_le_add (mul_le_mul_of_nonneg_left leading (sub_nonneg.mpr ordered)) error
    _ = _ := by ring

#print axioms commonFrequency_weighted_tail_interval_le

end

end ChenSections.MiddleRevised
