import ChenSections.UpperBranchPairs
import ChenSections.UpperBranchSwitched

namespace ChenSections.UpperBranchPairBudget
open Real Finset UpperBranchPairs UpperBranchRect UpperSupportProof UpperBranchSwitched

/-- Count every enlarged switched rectangle using the actual two prime
sums and the prime counting bound on the long column. -/
theorem rectangular_pair_bound (hpsi : IntegratedPsiBound) (N : ℕ) {L : ℝ}
    (hN : 0 < (N:ℝ)) (hlogN : log N=L) (hL : 4600 ≤ L)
    (hpi : ∀ x : ℝ, exp (L/3) ≤ x → ((UpperProduct.primesAtMost x).card:ℝ) ≤ (1+4/L)*x/log x) :
    (∑ i ∈ occupied N (exp (0.089*L)) (exp (L/3)),
      ((rectPairs N (blockStart (exp (0.089*L)) i) (blockEnd (exp (0.089*L)) (exp (L/3)) i)
        (exp (L/3))).card:ℝ)) ≤
      (1.0001*(1+4/L)*N/L)*((∫ u in (0.089:ℝ)..(1/3:ℝ), log (2-3*u)/(u*(1-u))) +
      2/L^2+(log ((1/3)/0.089)+2/L^2)*(6*log 1.0001/L+8/L^2)) := by
  let P := primeInterval (exp (0.089*L)) (exp (L/3))
  let R := fun q => smallerPrimes N q (exp (L/3))
  let C := 1.0001*(1+4/L)*N/L
  let outer := fun q : ℕ => log (2-3*(log q/L))/(1-log q/L) + (6*log 1.0001/L+8/L^2)
  have hL0 : 0 < L := by linarith
  have hC : 0 ≤ C := by unfold C; positivity
  have hlog := log_pos (by norm_num : (1:ℝ)<1.0001)
  have hlog' : log 1.0001 ≤ 0.0001 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.0001)]
  have hQ {q : ℕ} (hq : q ∈ P) : q.Prime ∧ log q/L ∈ Set.Icc 0.089 (1/3) := by
    obtain ⟨hp,hz,hy⟩ := mem_primeInterval.mp hq
    have hp0 : 0 < (q:ℝ) := by exact_mod_cast hp.pos
    have hl := log_le_log (exp_pos _) hz
    have hu := log_lt_log hp0 hy
    rw [log_exp] at hl hu
    exact ⟨hp,(le_div_iff₀ hL0).mpr hl,(div_le_iff₀ hL0).mpr (by linarith)⟩
  have hR {q r : ℕ} (hq : q ∈ P) (hr : r ∈ R q) :
      r.Prime ∧ log r/L ∈ Set.Icc (1/3) ((1-log q/L)/2+log 1.0001/(2*L)) := by
    obtain ⟨_,hp,hy,hsq⟩ := mem_filter.mp hr
    have hq0 : 0 < (q:ℝ) := by exact_mod_cast (hQ hq).1.pos
    have hr0 : 0 < (r:ℝ) := by exact_mod_cast hp.pos
    have hl := log_le_log (exp_pos _) hy
    rw [log_exp] at hl
    have hh := log_le_log (mul_pos hq0 (sq_pos_of_pos hr0)) hsq
    rw [log_mul hq0.ne' (sq_pos_of_pos hr0).ne',log_pow,
      log_mul (by norm_num) hN.ne',hlogN] at hh
    refine ⟨hp,(le_div_iff₀ hL0).mpr (by linarith),?_⟩
    field_simp [hL0.ne']
    nlinarith only [hh]
  have hpoint {q r : ℕ} (hq : q ∈ P) (hr : r ∈ R q) :
      ((UpperProduct.primesAtMost (1.0001*(N:ℝ)/((q:ℝ)*(r:ℝ)))).card:ℝ) ≤
        (C/q)*((1/(1-log q/L-log r/L))/r) := by
    let x := 1.0001*(N:ℝ)/((q:ℝ)*(r:ℝ))
    obtain ⟨_,hp,hy,hsq⟩ := mem_filter.mp hr
    have hq0 : 0 < (q:ℝ) := by exact_mod_cast (hQ hq).1.pos
    have hr0 : 0 < (r:ℝ) := by exact_mod_cast hp.pos
    have hx : (r:ℝ) ≤ x := (le_div_iff₀ (mul_pos hq0 hr0)).mpr (by nlinarith only [hsq])
    have hpx := hpi x (hy.trans hx)
    have hlogx : log x = log 1.0001 + L - log q - log r := by
      unfold x
      rw [log_div (mul_pos (by norm_num) hN).ne' (mul_pos hq0 hr0).ne',
        log_mul (by norm_num) hN.ne',log_mul hq0.ne' hr0.ne',hlogN]
      ring
    have hu := (div_le_iff₀ hL0).mp (hQ hq).2.2
    have hv := (hR hq hr).2.2
    have hv' : log r ≤ (L-log q)/2 + log 1.0001/2 := by
      field_simp [hL0.ne'] at hv
      linarith only [hv]
    have hden : 0 < L-log q-log r := by linarith only [hlog',hL,hu,hv']
    apply hpx.trans
    calc
      _ ≤ (1+4/L)*x/(L-log q-log r) := div_le_div₀ (by positivity) le_rfl hden (by linarith only [hlogx,hlog])
      _ = _ := by
        unfold C x
        rw [show 1-log q/L-log r/L=(L-log q-log r)/L by field_simp]
        field_simp
  have hcard := Nat.cast_le (α:=ℝ) |>.mpr (count_by_prime_pairs N (y:=exp (L/3)) (exp_pos (0.089*L)))
  push_cast at hcard
  apply hcard.trans
  change (∑ q ∈ P, ∑ r ∈ R q, _) ≤ C*_
  calc
    _ ≤ ∑ q ∈ P, C*(outer q/q) := by
      apply sum_le_sum
      intro q hq
      have hq0 : 0 < (q:ℝ) := by exact_mod_cast (hQ hq).1.pos
      have hi := inner_prime_sum hpsi hL (hQ hq).2 (R q) (fun r hr => hR hq hr)
      calc
        _ ≤ ∑ r ∈ R q, (C/q)*((1/(1-log q/L-log r/L))/r) := sum_le_sum (fun r hr => hpoint hq hr)
        _ = (C/q)*∑ r ∈ R q, (1/(1-log q/L-log r/L))/r := (mul_sum ..).symm
        _ ≤ (C/q)*outer q := mul_le_mul_of_nonneg_left hi (div_nonneg hC hq0.le)
        _ = _ := by ring
    _ = C*(∑ q ∈ P, outer q/q) := (mul_sum ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      simpa only [outer,P,show (1/3:ℝ)*L=L/3 by ring] using outer_prime_sum hpsi hL

end ChenSections.UpperBranchPairBudget
