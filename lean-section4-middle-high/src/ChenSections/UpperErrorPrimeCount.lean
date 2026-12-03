import ChenSections.UpperErrorTheta
import ChenSections.UpperErrorProof

namespace ChenSections.UpperErrorPrimeCount

open Real Finset MeasureTheory UpperSupportProof UpperErrorTheta UpperProduct UpperErrorProof
open scoped Interval

private noncomputable def integrand (t : ℝ) := Chebyshev.theta t / (t*log t^2)

private theorem integrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable integrand volume a b := by
  have h : ContinuousOn (fun t : ℝ => (t*log t^2)⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlog : 0 < log t := log_pos (by linarith [ht.1])
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  unfold integrand
  simpa only [div_eq_mul_inv] using (Chebyshev.theta_mono.intervalIntegrable
    (μ := volume) (a := a) (b := b)).mul_continuousOn h

private theorem small_initial {x : ℝ} (hx : 0 < x) (hlog : 1400 ≤ log x) :
    4*exp (0.9*log x) ≤ 0.01*x/(log x)^2 := by
  have h1 : (800:ℝ) ≤ exp (log x/40) := by
    calc
      _ ≤ 2^10 := by norm_num
      _ ≤ (exp 1)^10 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp 10 := by rw [← exp_nat_mul]; norm_num
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have h2 : log x/40 ≤ exp (log x/40) := by linarith [add_one_le_exp (log x/40)]
  have h := mul_le_mul h1 h2 (by linarith) (exp_pos _).le
  rw [←exp_add,show log x/40 + log x/40 = log x/20 by ring] at h
  have h' : 20*log x ≤ exp (log x/20) := by linarith only [h]
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 20*log x) h' 2
  rw [sq (exp _),←exp_add,show log x/20 + log x/20 = 0.1*log x by ring] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq (exp_pos (0.9*log x)).le
  rw [←exp_add,show 0.9*log x+0.1*log x=log x by ring,exp_log hx] at hmul
  apply (le_div_iff₀ (sq_pos_of_pos (by linarith))).mpr
  nlinarith only [hmul]

private theorem theta_relative (hpsi : IntegratedPsiBound) {t : ℝ} (ht : 0 < t) (hl : 120 ≤ log t) :
    0.99*t ≤ Chebyshev.theta t ∧ Chebyshev.theta t ≤ 1.01*t := by
  have hb := abs_le.mp (theta_from_integratedPsi hpsi ht hl)
  have hs : t/(100*log t) ≤ t/100 := div_le_div_of_nonneg_left ht.le (by norm_num) (by linarith)
  constructor <;> linarith [hb.1,hb.2]

private theorem integral_upper (hpsi : IntegratedPsiBound) {x : ℝ} (hx : 0 < x) (hxlog : 1400 ≤ log x) :
    (∫ t in 2..x, integrand t) ≤ 1.27*x/(log x)^2 := by
  let a := exp (0.9*log x)
  have ha : 2 ≤ a := by dsimp [a]; linarith [add_one_le_exp (0.9*log x)]
  have hax : a ≤ x := (le_log_iff_exp_le hx).mp (by linarith)
  have hxlog0 : 0 < log x := by linarith
  have hlo : (∫ t in 2..a, integrand t) ≤ 4*a := by
    have h := intervalIntegral.integral_mono_on (μ:=volume) ha (integrable le_rfl ha)
      (g:=fun _ => (4:ℝ)) intervalIntegrable_const (fun t ht => ?_)
    · rw [intervalIntegral.integral_const,smul_eq_mul] at h
      linarith only [h]
    · have ht0 : 0 < t := by linarith [ht.1]
      have hθ := Chebyshev.theta_le_log4_mul_x ht0.le
      have hlog : log 2 ≤ log t := log_le_log (by norm_num) ht.1
      have h2 := log_two_gt_d9
      have h4 : log 4 < 1.4 := by
        rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
        linarith [log_two_lt_d9]
      have hs : (0.6:ℝ)^2 ≤ log t^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      unfold integrand
      apply (div_le_iff₀ (mul_pos ht0 (sq_pos_of_pos (by linarith)))).mpr
      exact hθ.trans (by nlinarith [mul_le_mul_of_nonneg_right h4.le ht0.le,
        mul_le_mul_of_nonneg_left hs ht0.le])
  have hhi : (∫ t in a..x, integrand t) ≤ 1.25*x/log x^2 := by
    have h := intervalIntegral.integral_mono_on (μ:=volume) hax (integrable ha hax)
      (g:=fun _ => 1.25/log x^2) intervalIntegrable_const (fun t ht => ?_)
    · rw [intervalIntegral.integral_const,smul_eq_mul] at h
      apply h.trans
      have := mul_le_mul_of_nonneg_right (by linarith : x-a≤x) (by positivity : 0 ≤ 1.25/log x^2)
      exact this.trans_eq (by ring)
    · have ht0 : 0 < t := by linarith [ht.1]
      have hl := log_le_log (show 0 < a by linarith) ht.1
      change log (exp _) ≤ _ at hl
      rw [log_exp] at hl
      have hθ := (theta_relative hpsi ht0 (by linarith)).2
      have hs := pow_le_pow_left₀ (by linarith : 0 ≤ 0.9*log x) hl 2
      unfold integrand
      apply (div_le_div_iff₀ (mul_pos ht0 (sq_pos_of_pos (by linarith))) (sq_pos_of_pos hxlog0)).mpr
      have hC : 1.01 * log x^2 ≤ 1.25*log t^2 := by nlinarith only [hs,sq_nonneg (log x)]
      nlinarith only [mul_le_mul_of_nonneg_right hθ (sq_nonneg (log x)),
        mul_le_mul_of_nonneg_right hC ht0.le]
  rw [←intervalIntegral.integral_add_adjacent_intervals (integrable le_rfl ha) (integrable ha hax)]
  have hi := small_initial hx hxlog
  change 4*a ≤ _ at hi
  have hp : 0 ≤ x/log x^2 := by positivity
  simp only [mul_div_assoc] at hhi hi ⊢
  linarith only [hlo,hhi,hi,hp]

private theorem integral_lower (hpsi : IntegratedPsiBound) {x : ℝ} (hx : 0 < x) (hxlog : 1400 ≤ log x) :
    0.49*x/log x^2 ≤ ∫ t in 2..x, integrand t := by
  have hx2 : 2 ≤ x/2 := by linarith [log_le_sub_one_of_pos hx]
  have hxx : x/2 ≤ x := by linarith
  have hlo : 0 ≤ ∫ t in 2..x/2, integrand t :=
    intervalIntegral.integral_nonneg hx2 (fun t ht => div_nonneg (Chebyshev.theta_nonneg _)
      (mul_nonneg (by linarith [ht.1]) (sq_nonneg _)))
  have h := intervalIntegral.integral_mono_on (μ:=volume) hxx
    (f:=fun _ => 0.99/log x^2) intervalIntegrable_const (integrable hx2 hxx) (fun t ht => ?_)
  · rw [intervalIntegral.integral_const,smul_eq_mul] at h
    rw [←intervalIntegral.integral_add_adjacent_intervals (integrable le_rfl hx2) (integrable hx2 hxx)]
    have : 0 ≤ x/log x^2 := by positivity
    rw [show (x-x/2)*(0.99/log x^2)=0.495*(x/log x^2) by ring] at h
    rw [mul_div_assoc]
    linarith only [h,hlo,this]
  · have ht0 : 0 < t := by linarith [ht.1]
    have hlo' := log_le_log (by positivity : 0<x/2) ht.1
    rw [log_div hx.ne' (by norm_num)] at hlo'
    have htlog : 120 ≤ log t := by linarith [log_two_lt_d9]
    have hθ := (theta_relative hpsi ht0 htlog).1
    have hlog := log_le_log ht0 ht.2
    have hs := pow_le_pow_left₀ (by linarith : 0 ≤ log t) hlog 2
    apply (div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (mul_pos ht0 (sq_pos_of_pos (by linarith)))).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 0.99*t),
      mul_le_mul_of_nonneg_right hθ (sq_nonneg (log x))]

/-- Explicit closed-endpoint prime count from the integrated ψ estimate. -/
theorem prime_count_bounds (hpsi : IntegratedPsiBound) {x : ℝ} (hx : 0 < x) (hlog : 1400 ≤ log x) :
    x/log x + 0.48*x/log x^2 ≤ ((primesAtMost x).card:ℝ) ∧
      ((primesAtMost x).card:ℝ) ≤ x/log x + 1.28*x/log x^2 := by
  have hcount : (primesAtMost x).card = Nat.primeCounting ⌊x⌋₊ := by
    simp [primesAtMost,Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]
  have hπ := Chebyshev.primeCounting_eq_theta_div_log_add_integral (by linarith [log_le_sub_one_of_pos hx] : 2 ≤ x)
  have hθ := abs_le.mp (theta_from_integratedPsi hpsi hx (by linarith))
  have hlow := integral_lower hpsi hx hlog
  have hhigh := integral_upper hpsi hx hlog
  change _ = _ + ∫ t in 2..x, integrand t at hπ
  rw [hcount,hπ]
  have hpos : 0 < log x := by linarith
  have hscale : (x/(100*log x))/log x = 0.01*x/log x^2 := by ring
  have h1 := div_le_div_of_nonneg_right hθ.1 hpos.le
  have h2 := div_le_div_of_nonneg_right hθ.2 hpos.le
  rw [neg_div,hscale,sub_div] at h1
  rw [hscale,sub_div] at h2
  simp only [mul_div_assoc] at hlow hhigh h1 h2 ⊢
  constructor <;> linarith only [hlow,hhigh,h1,h2]

theorem prime_count_above_y (hpsi : IntegratedPsiBound) {L x : ℝ} (hL : 4600 ≤ L)
    (hx : exp (L/3) ≤ x) :
    ((primesAtMost x).card:ℝ) ≤ (1+4/L)*x/log x := by
  have hx0 := (exp_pos (L/3)).trans_le hx
  have hxlog := (le_log_iff_exp_le hx0).mpr hx
  apply (prime_count_bounds hpsi hx0 (by linarith)).2.trans
  have ht : 0 < log x := by linarith
  have hl : 0 < L := by linarith
  field_simp
  nlinarith only [show 1.28*L ≤ 4*log x by linarith]

theorem ordinary_card_bounds (hpsi : IntegratedPsiBound) (N : ℕ) (hL : 4600 ≤ log N) :
    N/log N ≤ ((ordinaryPrimes N).card:ℝ) ∧
      ((ordinaryPrimes N).card:ℝ) ≤ (1+2/log N)*N/log N := by
  have hn : N ≠ 0 := by rintro rfl; norm_num at hL
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog : 0 < log N := by linarith
  have h := prime_count_bounds hpsi hN (by linarith)
  have hc : (fullPrimes N).card ≤ (primesAtMost N).card ∧
      (primesAtMost N).card ≤ (fullPrimes N).card+1 := by
    simp only [primesAtMost, fullPrimes,Nat.floor_natCast,Finset.range_add_one,Finset.filter_insert]
    by_cases hp : N.Prime
    · simp only [hp,ite_true]
      exact ⟨card_le_card (subset_insert _ _), card_insert_le _ _⟩
    · simp [hp]
  have hd := deleted_prime_bound (fullPrimes N) hn (fun p hp => (mem_filter.mp hp).2)
  have he : ((fullPrimes N).filter (fun p => p.Coprime N)) = ordinaryPrimes N := by
    ext p
    simp only [ordinaryPrimes,fullPrimes,mem_filter,mem_range]
    tauto
  rw [he] at hd
  have hcard : (ordinaryPrimes N).card ≤ (fullPrimes N).card := by
    rw [←he]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hpcount : (primesAtMost N).card ≤ (fullPrimes N).card+(1:ℝ) := by exact_mod_cast hc.2
  have hqtr := log_vs_quarter hN (by linarith)
  have hfour := pow_le_pow_left₀ (by linarith : 0 ≤ 10*log N)
    (show 10*log N ≤ (N:ℝ)^(1/4:ℝ) by linarith) 4
  have hpow : ((N:ℝ)^(1/4:ℝ))^4 = N := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hN.le]
    norm_num
  rw [hpow] at hfour
  have hcost : 2*log N+1 ≤ 0.48*N/log N^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hlog)).mpr
    nlinarith only [hfour,mul_nonneg (show 0 ≤ log N-1 by linarith)
      (pow_nonneg hlog.le 3),mul_nonneg (show 0 ≤ log N-1 by linarith) (sq_nonneg (log N))]
  constructor
  · linarith only [hpcount,hd,h.1,hcost,primeFactors_card_le N hn]
  · have hu : ((ordinaryPrimes N).card:ℝ) ≤ (primesAtMost N).card := by exact_mod_cast hcard.trans hc.1
    apply (hu.trans h.2).trans
    field_simp
    linarith

end ChenSections.UpperErrorPrimeCount
