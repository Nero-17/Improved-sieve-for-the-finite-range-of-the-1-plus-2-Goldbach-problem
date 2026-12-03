import ChenSections.MiddleRevisedCentralSelbergDecomposition
import ChenSections.MiddleRevisedCentralFrequencyEuler

namespace ChenSections.MiddleRevised

open Finset

noncomputable section

private theorem commonFrequency_selbergWeight_mul {a b : ℕ} (nonzeroA : a ≠ 0) (nonzeroB : b ≠ 0)
    (coprime : a.Coprime b) : upperSwitchSelbergWeight (a * b) = upperSwitchSelbergWeight a * upperSwitchSelbergWeight b := by
  have disjoint : Disjoint a.primeFactors b.primeFactors := by
    apply Finset.disjoint_left.mpr
    intro p memA memB
    have pA := Nat.dvd_of_mem_primeFactors memA
    have pB := Nat.dvd_of_mem_primeFactors memB
    have prime := Nat.prime_of_mem_primeFactors memA
    exact (prime.coprime_iff_not_dvd.mp (coprime.of_dvd_left pA)) pB
  unfold upperSwitchSelbergWeight
  rw [Nat.primeFactors_mul nonzeroA nonzeroB, Finset.prod_union disjoint]

private theorem commonFrequency_sharedFactor_totient_le {N j : ℕ} {R : ℝ} (member : j ∈ upperSwitchSelbergIndices N R) :
    commonFrequencySelbergC j * (∏ p ∈ j.primeFactors, (1 - 1 / ((p : ℝ) - 2))) ≤ 1 := by
  rw [commonFrequency_selbergC_eq_product member, ← Finset.prod_mul_distrib]
  have localNonneg (p : ℕ) (factor : p ∈ j.primeFactors) : 0 ≤ 1 - 1 / ((p : ℝ) - 2) := by
    have pLower : (7 : ℝ) < p := by exact_mod_cast (upperSwitchSelbergIndex_primeFacts member factor).2.1
    exact sub_nonneg.mpr ((div_le_one (by linarith only [pLower])).mpr (by linarith only [pLower]))
  calc
    _ ≤ ∏ _p ∈ j.primeFactors, (1 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro p factor
        have pLower : (7 : ℝ) < p := by exact_mod_cast (upperSwitchSelbergIndex_primeFacts member factor).2.1
        exact mul_nonneg (add_nonneg zero_le_one (one_div_nonneg.mpr (by linarith only [pLower]))) (localNonneg p factor)
      · intro p _
        nlinarith only [sq_nonneg (1 / ((p : ℝ) - 2))]
    _ = _ := by simp

/-- The actual Selberg weight permits a full character average on the fixed `Djv` modulus. -/
theorem commonFrequency_high_spectralAmplitude_le {N : ℕ} {R : ℝ} {selected : Finset ℕ} {pair : UpperSwitchSelbergPair}
    (selectedMem : selected ∈ upperSwitchSelbergHeadPrimes.powerset) (admissible : pair.IsAdmissible N R) :
    upperSwitchSelbergSpectralAmplitude N selected pair ≤
      ((8 * upperSwitchSelbergHeadDensity N) * (commonFrequencyHeadWeight N selected * upperSwitchSelbergWeight pair.r *
        commonFrequencySelbergC pair.v) * upperSwitchSelbergWeight pair.u) /
          ((commonFrequencyHeadModulus selected * pair.j * pair.v).totient : ℝ) := by
  let head := commonFrequencyHeadModulus selected
  let correction := ∏ p ∈ pair.selected, (1 - 1 / ((p : ℝ) - 2))
  let factor := (8 * upperSwitchSelbergHeadDensity N) * (commonFrequencyHeadWeight N selected *
    upperSwitchSelbergWeight pair.r * commonFrequencySelbergC pair.v) * upperSwitchSelbergWeight pair.u
  obtain ⟨_, jMem, uMem, vMem⟩ := UpperSwitchSelbergPair.components_mem admissible
  have jPos : 0 < pair.j := (mem_upperSwitchSelbergIndices.mp jMem).1
  have uPos : 0 < pair.u := (mem_upperSwitchSelbergIndices.mp uMem).1
  have vPos : 0 < pair.v := (mem_upperSwitchSelbergIndices.mp vMem).1
  have headPos : 0 < head := commonFrequency_head_modulus_pos selectedMem
  have headDvd := (commonFrequency_head_modulus_dvd selectedMem).trans (by decide : (105 : ℕ) ∣ 210)
  have headJ : head.Coprime pair.j :=
    ((((Nat.coprime_mul_iff_right.mp (mem_upperSwitchSelbergIndices.mp jMem).2.2.2).1).of_dvd_right headDvd).symm)
  have headV : head.Coprime pair.v :=
    ((((Nat.coprime_mul_iff_right.mp (mem_upperSwitchSelbergIndices.mp vMem).2.2.2).1).of_dvd_right headDvd).symm)
  have coprimes := UpperSwitchSelbergPair.components_coprime admissible
  have jU := coprimes.2.2.2.1
  have jV := coprimes.2.2.2.2.1
  have uV := coprimes.2.2.2.2.2
  have totientHeadPos : (0 : ℝ) < head.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr headPos)
  have totientPos : (0 : ℝ) < (head * pair.j * pair.v).totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos (Nat.mul_pos headPos jPos) vPos))
  have totient : ((head * pair.j * pair.v).totient : ℝ) = (head.totient : ℝ) * pair.j.totient * pair.v.totient := by
    rw [Nat.totient_mul (Nat.coprime_mul_iff_left.mpr ⟨headV, jV⟩), Nat.totient_mul headJ, Nat.cast_mul, Nat.cast_mul]
  have tailWeight : upperSwitchSelbergWeight pair.primitiveModulus =
      upperSwitchSelbergWeight pair.j * upperSwitchSelbergWeight pair.u * upperSwitchSelbergWeight pair.v := by
    rw [UpperSwitchSelbergPair.primitiveModulus_eq admissible.2.2,
      commonFrequency_selbergWeight_mul (Nat.mul_pos jPos uPos).ne' vPos.ne' (Nat.coprime_mul_iff_left.mpr ⟨jV, uV⟩),
      commonFrequency_selbergWeight_mul jPos.ne' uPos.ne' jU]
  have correctionBound : commonFrequencySelbergC pair.j * correction ≤ 1 := by
    unfold correction
    rw [← UpperSwitchSelbergPair.reconstruct_selected admissible]
    exact commonFrequency_sharedFactor_totient_le jMem
  have factorNonneg : 0 ≤ factor := by
    unfold factor
    have := (upperSwitchSelbergHeadDensity_pos N).le
    have := commonFrequency_head_weight_nonneg N selected
    have := upperSwitchSelbergWeight_nonneg pair.r
    have := commonFrequency_selbergC_nonneg pair.v
    have := upperSwitchSelbergWeight_nonneg pair.u
    positivity
  apply (le_div_iff₀ totientPos).mpr
  calc
    _ = factor * (commonFrequencySelbergC pair.j * correction) := by
      unfold upperSwitchSelbergSpectralAmplitude UpperSwitchSelbergPair.weight factor commonFrequencySelbergC correction
      rw [tailWeight]
      change _ * ((head * pair.j * pair.v).totient : ℝ) = _
      rw [totient]
      dsimp only [head] at totientHeadPos ⊢
      field_simp [totientHeadPos.ne']
    _ ≤ _ := mul_le_of_le_one_right factorNonneg correctionBound

#print axioms commonFrequency_high_spectralAmplitude_le

end

end ChenSections.MiddleRevised
