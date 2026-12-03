import ChenSections.UpperBranchOrdinary
import ChenSections.UpperErrors
import ChenSections.UpperErrorMertens

namespace ChenSections.UpperBranchAssembly
open Real Finset UpperSupport UpperSupportProof UpperProduct UpperBranchProof UpperBranchWeights
open UpperBranchOrdinary UpperMassProof UpperBranchMass UpperErrorProof
open scoped Classical

/-- The finite divisor rows actually needed for the ordinary branch. The
first row is lower and each row indexed by a distinguished prime is upper. -/
structure OrdinaryRows (N H : ℕ) (L : ℝ) (R : DivisorRow) (T : ℕ → DivisorRow) : Prop where
  bounded : R.bounded
  outer_bounded : ∀ q ∈ outerPrimes N (exp (0.089*L)) (exp ((1/3)*L)), (T q).bounded
  support : ∀ d ∈ R.divisors, d ∈ Finset.Icc 1 H ∧ d.Coprime N
  outer_support : ∀ q ∈ outerPrimes N (exp (0.089*L)) (exp ((1/3)*L)), ∀ d ∈ (T q).divisors,
    q*d ∈ Finset.Icc 1 H ∧ (q*d).Coprime N ∧ q.Coprime d ∧ ∀ p, p.Prime → p∣d → (p:ℝ)<exp (0.089*L)
  lower : ∀ p ∈ ordinaryPrimes N, R.value (N-p) ≤
      if survives (sievePrimes N (exp (0.089*L))) (N-p) then (1:ℝ) else 0
  upper : ∀ q ∈ outerPrimes N (exp (0.089*L)) (exp ((1/3)*L)), ∀ p ∈ progressionPrimes N q,
    (if survives (sievePrimes N (exp (0.089*L))) (N-p) then (1:ℝ) else 0) ≤ (T q).value (N-p)
  lower_mass : sieveProduct N (exp (0.089*L))*lowerFunction (0.4786/0.089) ≤ R.mass
  upper_mass : ∀ q ∈ outerPrimes N (exp (0.089*L)) (exp ((1/3)*L)),
    (T q).mass ≤ sieveProduct N (exp (0.089*L))*ordinaryWeight (log q/L)

/-- The ordinary finite sieve satisfies the exact numerical margin of
Section 3 from the indicated Rosser rows, prime-counting and Mertens inputs. -/
theorem ordinary_from_rows_budget (hpsi : IntegratedPsiBound)
    (N H : ℕ) (hN : N ≠ 0) (heven : Even N) {L : ℝ} (hlog : log N=L) (hL : 4600 ≤ L)
    (B E : ℝ) (hB : 0≤B)
    (hBE : (3/2)*(H:ℝ)*B ≤ E*(Manuscript.singularSeries N*N/L^2))
    (hA : (N:ℝ)/L ≤ (ordinaryPrimes N).card ∧
      ((ordinaryPrimes N).card:ℝ) ≤ (1+2/L)*N/L)
    (hap : ∀ d ∈ Finset.Icc 1 H, d.Coprime N →
      |((progressionPrimes N d).card:ℝ)-((ordinaryPrimes N).card:ℝ)/(d.totient:ℝ)| ≤ B)
    (R : DivisorRow) (T : ℕ → DivisorRow) (hrows : OrdinaryRows N H L R T) :
    (11.2273-9.0704-E)*(Manuscript.singularSeries N*N/L^2) <
      ((ordinarySurvivors N (exp (0.089*L))).card:ℝ) -
      (∑ q ∈ mediumPrimes N (exp (0.089*L)) (exp ((1/3)*L)),
        (((ordinarySurvivors N (exp (0.089*L))).filter (fun m => q∣m)).card:ℝ))/2 := by
  let V := sieveProduct N (exp (0.089*L))
  let U := Manuscript.singularSeries N
  let scale := U*N/L^2
  let A : ℝ := (ordinaryPrimes N).card
  let Q := outerPrimes N (exp (0.089*L)) (exp ((1/3)*L))
  let I := (∫ u in (0.089:ℝ)..(1/3), ordinaryWeight u/u) + 2*ordinaryWeight (1/3)/L^2
  have hL0 : 0 < L := by linarith
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hU : 0.74 < U := UpperErrors.singularSeries_gt N
  have hs : 0 < scale := div_pos (mul_pos (by linarith : 0<U) hN0) (sq_pos_of_pos hL0)
  have hA0 : 0 ≤ A := Nat.cast_nonneg _
  have hv := UpperErrorMertens.ordinary_product_from_integratedPsi hpsi N (exp (0.089*L)) hN heven (hlog ▸ hL)
    (exp_pos _) (by rw [log_exp,hlog])
  rw [log_exp] at hv
  rw [show (1:ℝ)/10^10=10^(-10:ℤ) by norm_num] at hv
  change (1-(10:ℝ)^(-10:ℤ))*U/(0.089*L) ≤ V ∧ V ≤ (1+(10:ℝ)^(-10:ℤ))*U/(0.089*L) at hv
  obtain ⟨hm0,hm1,_⟩ := main_budgets L hL
  change (1+2/L)*(1+10^(-10:ℤ))/(2*0.089*(1-10^(-15:ℤ)))*I < 9.0704 at hm1
  have hv0 : 0 ≤ V := (div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)).trans hv.1
  have hf : 0 ≤ lowerFunction (0.4786/0.089) :=
    nonneg_of_mul_nonneg_right (le_trans (by norm_num : (0:ℝ) ≤ 11.2273) hm0.le) (by norm_num)
  have hlow : 11.2273*scale < A*R.mass := by
    calc
      _ < ((1-10^(-10:ℤ))/0.089*lowerFunction (0.4786/0.089))*scale := mul_lt_mul_of_pos_right hm0 hs
      _ = ((N:ℝ)/L)*(((1-10^(-10:ℤ))*U/(0.089*L))*lowerFunction (0.4786/0.089)) := by unfold scale; ring
      _ ≤ A*R.mass := mul_le_mul hA.1 ((mul_le_mul_of_nonneg_right hv.1 hf).trans hrows.lower_mass)
        (by apply mul_nonneg _ hf; exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)) hA0
  have hsum := ordinary_prime_sum hpsi hL N
  change (∑ q ∈ Q, ordinaryWeight (log q/L)/(q.totient:ℝ)) ≤ I/(1-10^(-15:ℤ)) at hsum
  have hsum0 : 0 ≤ ∑ q ∈ Q, ordinaryWeight (log q/L)/(q.totient:ℝ) := by
    apply sum_nonneg
    intro q hq
    obtain ⟨_,hp,ha,hb⟩ := mem_filter.mp (mem_filter.mp hq).1
    have hp0 : 0 < (q:ℝ) := by exact_mod_cast hp.pos
    have hx := log_le_log (exp_pos _) ha
    have hy := log_lt_log hp0 hb
    rw [log_exp] at hx hy
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply upperFunction_nonneg
    constructor
    · apply (le_div_iff₀ (by norm_num)).mpr
      linarith only [(div_lt_iff₀ hL0).mpr hy]
    · unfold UpperSieveIntegrals.sieveParameter
      apply (div_le_iff₀ (by norm_num)).mpr
      linarith only [(le_div_iff₀ hL0).mpr hx]
  have hupper : (∑ q ∈ Q, (A/(q.totient:ℝ))*(T q).mass)/2 < 9.0704*scale := by
    calc
      _ ≤ (A*V)*(∑ q ∈ Q, ordinaryWeight (log q/L)/(q.totient:ℝ))/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        rw [mul_sum]; apply sum_le_sum
        intro q hq
        calc
          _ ≤ (A/(q.totient:ℝ))*(V*ordinaryWeight (log q/L)) :=
            mul_le_mul_of_nonneg_left (hrows.upper_mass _ hq) (div_nonneg hA0 (Nat.cast_nonneg _))
          _ = _ := by ring
      _ ≤ (((1+2/L)*N/L)*((1+10^(-10:ℤ))*U/(0.089*L)))*(I/(1-10^(-15:ℤ)))/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul (mul_le_mul hA.2 hv.2 hv0 (by positivity)) hsum hsum0
          (by apply mul_nonneg (by positivity); exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity))
      _ = ((1+2/L)*(1+10^(-10:ℤ))/(2*0.089*(1-10^(-15:ℤ)))*I)*scale := by unfold scale; ring
      _ < _ := mul_lt_mul_of_pos_right hm1 hs
  have hfinite := ordinary_difference N H (exp (0.089*L)) (exp ((1/3)*L)) _ R T
    hB hrows.bounded hrows.outer_bounded hrows.support hrows.outer_support hap hrows.lower hrows.upper
  change A*R.mass-(∑ q ∈ Q, (A/(q.totient:ℝ))*(T q).mass)/2-
    (3/2)*(H:ℝ)*B ≤ _ at hfinite
  change (3/2)*(H:ℝ)*B ≤ E*scale at hBE
  change (11.2273-9.0704-E)*scale < _
  linarith only [hlow,hupper,hBE,hfinite]

theorem ordinary_from_rows (hpsi : IntegratedPsiBound)
    (N H : ℕ) (hN : N ≠ 0) (heven : Even N) {L : ℝ} (hlog : log N=L) (hL : 4600 ≤ L)
    (hH : (H:ℝ) ≤ √N/(L^3*√L))
    (hA : (N:ℝ)/L ≤ (ordinaryPrimes N).card ∧
      ((ordinaryPrimes N).card:ℝ) ≤ (1+2/L)*N/L)
    (hap : ∀ d ∈ Finset.Icc 1 H, d.Coprime N →
      |((progressionPrimes N d).card:ℝ)-((ordinaryPrimes N).card:ℝ)/(d.totient:ℝ)| ≤ 0.195*√N*L)
    (R : DivisorRow) (T : ℕ → DivisorRow) (hrows : OrdinaryRows N H L R T) :
    (11.2273-9.0704-0.00583)*(Manuscript.singularSeries N*N/L^2) <
      ((ordinarySurvivors N (exp (0.089*L))).card:ℝ) -
      (∑ q ∈ mediumPrimes N (exp (0.089*L)) (exp ((1/3)*L)),
        (((ordinarySurvivors N (exp (0.089*L))).filter (fun m => q∣m)).card:ℝ))/2 := by
  have hL0 : 0<L := by linarith
  have hN0 : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hU := UpperErrors.singularSeries_gt N
  have hs : 0 < Manuscript.singularSeries N*N/L^2 := div_pos (mul_pos (by linarith) hN0) (sq_pos_of_pos hL0)
  apply ordinary_from_rows_budget hpsi N H hN heven hlog hL _ _ (by positivity) _ hA hap R T hrows
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by norm_num : (0:ℝ)≤3/2))
    (by positivity : 0 ≤ 0.195*√(N:ℝ)*L))
  have hap' := UpperErrors.progression_budget N L (Manuscript.singularSeries N) hN0 hL0 hU.le
  have he := (div_le_iff₀ hs).mp (hap'.trans (UpperPositivity.ap_error_on_halfline hL).le)
  convert he using 1; ring

end ChenSections.UpperBranchAssembly
