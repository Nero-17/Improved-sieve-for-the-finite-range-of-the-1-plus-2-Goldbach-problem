import ChenSections.UpperBranchHarmonic
import ChenSections.UpperDecay
import ChenSections.UpperSupportProof
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace ChenSections.UpperBranchPrimeSums
open Real Set Finset
open ChenSections.UpperSupportProof ChenSections.UpperBranchHarmonic

/-- The prime harmonic interval estimate in logarithmic coordinates, uniform
throughout the parameter range of the ordinary and switched sieves. -/
theorem scaled_harmonic (hpsi : IntegratedPsiBound) {L a b : ℝ}
    (hL : 4600 ≤ L) (ha : 0.089 ≤ a) (hab : a ≤ b) :
    (∑ p ∈ primeInterval (exp (a*L)) (exp (b*L)), 1/(p:ℝ)) ≤ log (b/a) + 1/L^2 := by
  have hLpos : 0 < L := by linarith
  have haL : 0.089*L ≤ a*L := mul_le_mul_of_nonneg_right ha hLpos.le
  have hbL : 0.089*L ≤ b*L := mul_le_mul_of_nonneg_right (ha.trans hab) hLpos.le
  have h := prime_harmonic_interval hpsi (exp (a*L)) (exp (b*L))
    (by linarith [add_one_le_exp (a*L)]) (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hLpos.le))
  rw [log_exp,log_exp, mul_div_mul_right _ _ hLpos.ne'] at h
  apply h.trans
  apply add_le_add le_rfl
  have hdec := UpperDecay.power_exp_bound 1 (c:=0.089/6)
    (by norm_num : (0:ℝ)<4600) hL (by norm_num)
  have hstart : exp (-(0.089/6)*4600) ≤ (2:ℝ)^(-20:ℤ) := by
    calc
      _ ≤ exp (-((20:ℕ)*log 2)) := by apply exp_le_exp.mpr; norm_num; linarith [log_two_lt_d9]
      _ = _ := by rw [exp_neg,exp_nat_mul,exp_log (by norm_num)]; norm_num
  simp only [pow_one] at hdec
  have hsmall : L*exp (-(0.089/6)*L) ≤ 0.005 := by
    exact hdec.trans ((mul_le_mul_of_nonneg_left hstart (by norm_num : (0:ℝ)≤4600)).trans (by norm_num))
  have hpow {c k : ℝ} (hc : 0.089*L ≤ c*L) (hk : k ≤ -(1/6:ℝ)) :
      exp (c*L)^k ≤ exp (-(0.089/6)*L) := by
    rw [rpow_def_of_pos (exp_pos _),log_exp]
    apply exp_le_exp.mpr
    have hc0 : 0 ≤ c*L := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left hk hc0,hc]
  unfold harmonicErrorBudget
  rw [log_exp,log_exp]
  have ha0 : 0 < a*L := by linarith
  have hb0 : 0 < b*L := by linarith
  have hbase : 0 < 0.089*L := by positivity
  calc
    _ ≤ (0.44*exp (-(0.089/6)*L)+0.36*exp (-(0.089/6)*L))/(0.089*L) +
          (0.48*exp (-(0.089/6)*L)+0.36*exp (-(0.089/6)*L))/(0.089*L) := by
      apply add_le_add
      · apply div_le_div₀ (by positivity) _ hbase haL
        exact add_le_add (mul_le_mul_of_nonneg_left (hpow haL (by norm_num)) (by norm_num))
          (mul_le_mul_of_nonneg_left (hpow haL (by norm_num)) (by norm_num))
      · apply div_le_div₀ (by positivity) _ hbase hbL
        exact add_le_add (mul_le_mul_of_nonneg_left (hpow hbL (by norm_num)) (by norm_num))
          (mul_le_mul_of_nonneg_left (hpow hbL (by norm_num)) (by norm_num))
    _ ≤ _ := by
      rw [←add_div,div_le_div_iff₀ hbase (sq_pos_of_pos hLpos)]
      nlinarith only [mul_le_mul_of_nonneg_right hsmall hLpos.le,hLpos.le]

private theorem location {L a b : ℝ} {p : ℕ} (hL : 0 < L)
    (hp : p ∈ primeInterval (exp (a*L)) (exp (b*L))) :
    log p/L ∈ Icc a b := by
  obtain ⟨hprime,ha,hb⟩ := mem_primeInterval.mp hp
  have hp0 : (0:ℝ)<p := by exact_mod_cast hprime.pos
  exact ⟨(le_div_iff₀ hL).mpr (exp_le_exp.mp (by simpa only [exp_log hp0] using ha)),
    (div_le_iff₀ hL).mpr (exp_lt_exp.mp (by simpa only [exp_log hp0] using hb)).le⟩

theorem monotone_prime_sum (hpsi : IntegratedPsiBound) {L a b : ℝ}
    (hL : 4600 ≤ L) (ha : 0.089 ≤ a) (hab : a ≤ b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a b)) (hinc : MonotoneOn w (Icc a b)) (hw0 : 0 ≤ w a) :
    (∑ p ∈ primeInterval (exp (a*L)) (exp (b*L)), w (log p/L)/(p:ℝ)) ≤
      (∫ t in a..b, w t/t) + w b/L^2 := by
  have hL0 : 0 < L := by linarith
  have ha0 : 0 < a := by linarith
  have h := monotone_atomic_sum (primeInterval (exp (a*L)) (exp (b*L)))
    (fun p => log p/L) (fun p => 1/(p:ℝ)) w (fun t => 1/t) hab
    (by positivity : 0 ≤ 1/L^2) (fun _ hp => location hL0 hp) (fun _ _ => by positivity)
    hw hinc hw0 (continuousOn_const.div continuousOn_id (fun t ht => by linarith [ht.1]))
    (fun t ht => one_div_nonneg.mpr (ha0.le.trans ht.1))
  have ht (x : ℝ) (hx : x ∈ Icc a b) :
      (∑ p ∈ (primeInterval (exp (a*L)) (exp (b*L))).filter (fun (p:ℕ) => x ≤ log (p:ℝ)/L),
         1/(p:ℝ)) ≤ (∫ t in x..b, 1/t) + 1/L^2 := by
    rw [integral_one_div_of_pos (ha0.trans_le hx.1) (ha0.trans_le hab)]
    apply le_trans _ (scaled_harmonic hpsi hL (ha.trans hx.1) hx.2)
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp,hpx⟩ := mem_filter.mp hp
      obtain ⟨hprime,_,hb⟩ := mem_primeInterval.mp hp
      have hp0 : (0:ℝ)<p := by exact_mod_cast hprime.pos
      refine mem_primeInterval.mpr ⟨hprime,?_,hb⟩
      simpa only [exp_log hp0] using exp_le_exp.mpr ((le_div_iff₀ hL0).mp hpx)
    · intros; positivity
  simpa only [div_eq_mul_inv,one_mul,mul_comm (L^2)⁻¹] using h ht

theorem antitone_prime_sum (hpsi : IntegratedPsiBound) {L a b : ℝ}
    (hL : 4600 ≤ L) (ha : 0.089 ≤ a) (hab : a ≤ b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a b)) (hdec : AntitoneOn w (Icc a b)) (hw0 : 0 ≤ w b) :
    (∑ p ∈ primeInterval (exp (a*L)) (exp (b*L)), w (log p/L)/(p:ℝ)) ≤
      (∫ t in a..b, w t/t) + w a/L^2 := by
  have hL0 : 0 < L := by linarith
  have ha0 : 0 < a := by linarith
  have h := antitone_atomic_sum (primeInterval (exp (a*L)) (exp (b*L)))
    (fun p => log p/L) (fun p => 1/(p:ℝ)) w (fun t => 1/t) hab
    (by positivity : 0 ≤ 1/L^2) (fun _ hp => location hL0 hp) (fun _ _ => by positivity)
    hw hdec hw0 (continuousOn_const.div continuousOn_id (fun t ht => by linarith [ht.1]))
    (fun t ht => one_div_nonneg.mpr (ha0.le.trans ht.1))
  have ht (x : ℝ) (hx : x ∈ Icc a b) :
      (∑ p ∈ (primeInterval (exp (a*L)) (exp (b*L))).filter (fun (p:ℕ) => log (p:ℝ)/L ≤ x),
        1/(p:ℝ)) ≤ (∫ t in a..x, 1/t) + 1/L^2 := by
    rw [integral_one_div_of_pos ha0 (ha0.trans_le hx.1)]
    apply le_of_forall_pos_le_add
    intro ε hε
    have hx0 : 0 < x := ha0.trans_le hx.1
    have hx' : x < x*exp ε := by nlinarith only [mul_lt_mul_of_pos_left (one_lt_exp_iff.mpr hε) hx0]
    have hh := scaled_harmonic hpsi hL ha (hx.1.trans hx'.le)
    rw [show x*exp ε/a = (x/a)*exp ε by ring,
      log_mul (div_pos hx0 ha0).ne' (exp_pos _).ne',log_exp] at hh
    apply le_trans _ (hh.trans_eq (by ring))
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp,hpx⟩ := mem_filter.mp hp
      obtain ⟨hprime,ha',_⟩ := mem_primeInterval.mp hp
      have hp0 : (0:ℝ)<p := by exact_mod_cast hprime.pos
      refine mem_primeInterval.mpr ⟨hprime,ha',?_⟩
      simpa only [exp_log hp0] using
        (exp_lt_exp.mpr (((div_le_iff₀ hL0).mp hpx).trans_lt (mul_lt_mul_of_pos_right hx' hL0)))
    · intros; positivity
  simpa only [div_eq_mul_inv,one_mul,mul_comm (L^2)⁻¹] using h ht

end ChenSections.UpperBranchPrimeSums
