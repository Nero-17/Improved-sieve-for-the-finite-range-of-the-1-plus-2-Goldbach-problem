import ChenSections.LowerOrdinaryProofAmplitude
import ChenSections.LowerOrdinaryProofNormalization
import ChenSections.LowerOrdinaryProofFullUpper

/-! Real principal and remainder expressions at the actual sieve primes,
including the complete nonnegative conductor cost used for deleting primes. -/

namespace ChenSections.LowerOrdinaryProof
open scoped BigOperators Classical
noncomputable section

def rowConductorCost (q j : ℕ) (H E : Finset ℕ) : ℝ :=
  outerZeroBase q j + 0.00001 + (50/193)*
    (Real.log ((∏ p ∈ E, p : ℕ) : ℝ) + (∑ p ∈ H, Real.log (p : ℝ))/2)

def rowRemainder (q j : ℕ) (H T : Finset ℕ) : ℝ :=
  conductorAmplitude T realDensity (fun E => secondOrderCoefficient T E realDensity)
    (rowConductorCost q j H)

theorem actual_upper_amplitude {N q j : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 43)
    (hq : q.Prime) (hj : 0 < j) (hNv : N.Coprime (q^j))
    (H T : Finset ℕ) (hH : H ⊆ LowerOrdinary.firstCellSievePrimes N)
    (hT : T ⊆ LowerOrdinary.firstCellSievePrimes N) (hd : Disjoint H T)
    (hv : (q^j).Coprime (∏ p ∈ H ∪ T, p)) (hfull : fullOuterCharacterEstimate N q j H T) :
    siftedProgression N (q^j) ≤
      ((N : ℝ)/6)/(q^j).totient * survivalProduct H * secondOrderCoefficient T ∅ realDensity +
      survivalProduct H * Real.sqrt N * (2 : ℝ)^H.card * rowRemainder q j H T + 15*(Real.log N/4) := by
  have h := upper_from_full_quadratic hN hlo hhi hq hj hNv H T hH hT hd hv hfull
  apply h.trans_eq
  refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) rfl
  · have h₁ : ((survivalProduct H : ℝ) : ℂ) = ∏ p ∈ H, (1-primeDensity p) := by
      change (((∏ p ∈ H, (1-realDensity p)) : ℝ) : ℂ) = _
      push_cast
      simp only [density_to_complex]
    have heq : quadraticUpper T primeDensity * (((N : ℂ)/6)/((q^j).totient : ℂ) *
        ∏ p ∈ H, (1-primeDensity p)) =
        (((N : ℝ)/6/(q^j).totient * survivalProduct H * secondOrderCoefficient T ∅ realDensity : ℝ) : ℂ) := by
      rw [← quadratic_upper_to_real,← h₁]
      push_cast
      ring
    rw [heq,Complex.ofReal_re]
  · let scale := survivalProduct H * Real.sqrt N * (2 : ℝ)^H.card
    have hfun : (fun E : Finset ℕ => ((∏ p ∈ H, (1-1/((p : ℝ)-1))) *
        ∏ p ∈ E, (1-1/((p : ℝ)-1))) * Real.sqrt N * (2 : ℝ)^H.card *
          (outerZeroBase q j+0.00001 + (50/193)*(Real.log ((∏ p ∈ E, p : ℕ) : ℝ) +
            (∑ p ∈ H, Real.log (p : ℝ))/2))) =
        fun E => (∏ p ∈ E, (1-realDensity p))*(scale*rowConductorCost q j H E) := by
      funext E
      unfold scale survivalProduct realDensity rowConductorCost
      ring
    rw [hfun,upper_absolute_amplitude]
    unfold rowRemainder conductorAmplitude
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro E _
    dsimp only [scale]
    ring

theorem outer_base_nonnegative {q j : ℕ} (hq : 59 ≤ q) (hj : 1 ≤ j) : 0 ≤ outerZeroBase q j := by
  have hqr : (59 : ℝ) ≤ q := by exact_mod_cast hq
  have hqlog : (65/16 : ℝ) < Real.log q := by
    apply (Real.lt_log_iff_exp_lt (by positivity : 0 < (q : ℝ))).mpr
    exact LowerOrdinary.first_cell_cutoff.2.trans_le hqr
  have hmul := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ j by exact_mod_cast hj) (show 0 ≤ Real.log q by linarith)
  have hp : (0:ℝ) ≤ 0.61/(q^j).totient := by positivity
  unfold outerZeroBase
  linarith

theorem row_cost_positive {q j : ℕ} (hq : 59 ≤ q) (hj : 1 ≤ j) (H E : Finset ℕ)
    (hH : ∀ p ∈ H, 1 ≤ p) (hE : ∀ p ∈ E, 1 ≤ p) : 0 ≤ rowConductorCost q j H E := by
  have hh := Finset.sum_nonneg (s := H) (fun p hp => Real.log_nonneg (by exact_mod_cast hH p hp : (1:ℝ) ≤ p))
  have he := Finset.one_le_prod (fun p hp => hE p hp)
  have hlog := Real.log_nonneg (by exact_mod_cast he : (1:ℝ) ≤ (∏ p ∈ E, p : ℕ))
  unfold rowConductorCost
  linarith [outer_base_nonnegative hq hj]

theorem row_cost_mono {q j : ℕ} {H H' E E' : Finset ℕ} (hH : H ⊆ H') (hE : E ⊆ E')
    (hpH : ∀ p ∈ H', 1 ≤ p) (hpE : ∀ p ∈ E', 1 ≤ p) :
    rowConductorCost q j H E ≤ rowConductorCost q j H' E' := by
  have h₁ := Finset.sum_le_sum_of_subset_of_nonneg hH (fun p hp _ =>
    Real.log_nonneg (by exact_mod_cast hpH p hp : (1:ℝ) ≤ p))
  have he₀ := Finset.one_le_prod (s := E) (fun p hp => hpE p (hE hp))
  have h₂ : (∏ p ∈ E, p) ≤ ∏ p ∈ E', p := by
    rw [← Finset.prod_sdiff (f := fun p : ℕ => p) hE]
    exact Nat.le_mul_of_pos_left _ (Finset.prod_pos (fun p h => hpE p (Finset.mem_sdiff.mp h).1))
  have hlog := Real.log_le_log (show 0 < ((∏ p ∈ E, p : ℕ) : ℝ) by exact_mod_cast he₀)
    (by exact_mod_cast h₂ : ((∏ p ∈ E, p : ℕ) : ℝ) ≤ (∏ p ∈ E', p : ℕ))
  unfold rowConductorCost
  linarith

end
end ChenSections.LowerOrdinaryProof
