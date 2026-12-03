import SwitchedTripleReindex
import ChenSections.MiddleQuadraticProfile

namespace UnifiedSievePilot

open Finset Real ChenMiddle.Conversion ChenSections.SectionFourPrincipal

noncomputable section

/-- The exact logarithm in the physical prime-complement weight is bounded
above by the polynomial Mellin profile at the same product point. -/
theorem quadraticPrimeWeight_le_MellinProfile {N p : ℕ} (pPositive : 0 < p) (pBelow : p < N)
    (lengthPositive : 0 < log (N : ℝ)) (degree : ℕ) :
    quadraticPrimeWeight N p ≤
      log (N : ℝ) * quadraticProfile (log (N : ℝ)) degree (1 - (p : ℝ) / N) := by
  let position := 1 - (p : ℝ) / N
  have positive : (0 : ℝ) < N := Nat.cast_pos.mpr (pPositive.trans pBelow)
  have primePositive : (0 : ℝ) < p := Nat.cast_pos.mpr pPositive
  have positionNonnegative : 0 ≤ position :=
    sub_nonneg.mpr ((div_le_one positive).mpr (by exact_mod_cast pBelow.le))
  have positionBelowOne : position < 1 := sub_lt_self _ (div_pos primePositive positive)
  have fraction : (p : ℝ) / N = 1 - position := by unfold position; ring
  have scaled : (N : ℝ) * (1 - position) = p := by rw [← fraction]; field_simp
  let series := ∑ j ∈ range degree, position ^ (j + 1) / ((j : ℝ) + 1)
  have seriesSum := hasSum_pow_div_log_of_abs_lt_one (x := position)
    (by simpa [abs_of_nonneg positionNonnegative] using positionBelowOne)
  have seriesBound := seriesSum.summable.sum_le_tsum (range degree) (fun j _ => by positivity)
  rw [seriesSum.tsum_eq] at seriesBound
  have logarithm : log (p : ℝ) ≤ log (N : ℝ) - series := by
    rw [← scaled, log_mul positive.ne' (sub_pos.mpr positionBelowOne).ne']
    change series ≤ -log (1 - position) at seriesBound
    linarith only [seriesBound]
  have scaledSeries :
      (∑ j ∈ range degree, position ^ (j + 1) / (log (N : ℝ) * ((j : ℝ) + 1))) =
        series / log (N : ℝ) := by
    unfold series
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro j _
    rw [div_div, mul_comm (log (N : ℝ))]
  have exactScale : log (N : ℝ) * (1 - series / log (N : ℝ)) = log (N : ℝ) - series := by
    field_simp [lengthPositive.ne']
  change log (p : ℝ) * ((p : ℝ) / N) * position ≤
    log (N : ℝ) * quadraticProfile (log (N : ℝ)) degree position
  rw [fraction, quadraticProfile, ite_eq_left ⟨positionNonnegative, positionBelowOne.le⟩,
    quadraticWeight, scaledSeries]
  have weighted := mul_le_mul_of_nonneg_right logarithm
    (mul_nonneg (sub_nonneg.mpr positionBelowOne.le) positionNonnegative)
  calc
    _ ≤ (log (N : ℝ) - series) * ((1 - position) * position) := by
      rw [mul_assoc]
      exact weighted
    _ = _ := by
      rw [← exactScale]
      ring

theorem quadraticPrimeWeight_complement_le_MellinProfile {N product : ℕ}
    (productPositive : 0 < product) (productBelow : product < N)
    (lengthPositive : 0 < log (N : ℝ)) :
    quadraticPrimeWeight N (N - product) ≤
      log (N : ℝ) * quadraticProfile (log (N : ℝ)) 4 ((product : ℝ) / N) := by
  have complementPositive : 0 < N - product := by omega
  have complementBelow : N - product < N := by omega
  have result := quadraticPrimeWeight_le_MellinProfile complementPositive complementBelow lengthPositive 4
  have argument : 1 - ((N - product : ℕ) : ℝ) / N = (product : ℝ) / N := by
    rw [Nat.cast_sub productBelow.le]
    have positive : (0 : ℝ) < N := Nat.cast_pos.mpr (productPositive.trans productBelow)
    field_simp [positive.ne']
    ring
  rwa [argument] at result

#print axioms quadraticPrimeWeight_complement_le_MellinProfile

end

end UnifiedSievePilot
