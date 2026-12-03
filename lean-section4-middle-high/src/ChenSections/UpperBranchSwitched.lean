import ChenSections.UpperBranchPrimeSums
import ChenSections.SwitchedIntegral

namespace ChenSections.UpperBranchSwitched
open Real Finset Set UpperSupportProof UpperBranchHarmonic UpperBranchPrimeSums

private theorem harmonic_closed (hpsi : IntegratedPsiBound) {L a b : ℝ}
    (hL : 4600 ≤ L) (ha : 0.089 ≤ a) (hab : a ≤ b)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ log p/L ∈ Set.Icc a b) :
    (∑ p ∈ S, 1/(p:ℝ)) ≤ log (b/a)+1/L^2 := by
  have ha0 : 0 < a := by linarith
  have hb0 := ha0.trans_le hab
  have hL0 : 0 < L := by linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  have hε' : b < b*exp ε := by nlinarith only [mul_lt_mul_of_pos_left (one_lt_exp_iff.mpr hε) hb0]
  have hh := scaled_harmonic hpsi hL ha (hab.trans hε'.le)
  rw [show b*exp ε/a=(b/a)*exp ε by ring,log_mul (div_pos hb0 ha0).ne' (exp_pos _).ne',log_exp] at hh
  apply le_trans _ (hh.trans_eq (by ring))
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpr,hpa,hpb⟩ := hS p hp
    have hp0 : (0:ℝ)<p := by exact_mod_cast hpr.pos
    refine mem_primeInterval.mpr ⟨hpr,?_,?_⟩
    · simpa only [exp_log hp0] using exp_le_exp.mpr ((le_div_iff₀ hL0).mp hpa)
    · simpa only [exp_log hp0] using
        (exp_lt_exp.mpr (((div_le_iff₀ hL0).mp hpb).trans_lt (mul_lt_mul_of_pos_right hε' hL0)))
  · intros; positivity

private theorem monotone_closed (hpsi : IntegratedPsiBound) {L a b : ℝ}
    (hL : 4600 ≤ L) (ha : 0.089 ≤ a) (hab : a ≤ b)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ log p/L ∈ Set.Icc a b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Set.Icc a b)) (hinc : MonotoneOn w (Set.Icc a b)) (hw0 : 0 ≤ w a) :
    (∑ p ∈ S, w (log p/L)/(p:ℝ)) ≤ (∫ x in a..b, w x/x)+w b/L^2 := by
  have ha0 : 0 < a := by linarith
  have h := monotone_atomic_sum S (fun p => log p/L) (fun p => 1/(p:ℝ)) w (fun t => 1/t) hab
    (by positivity : 0 ≤ 1/L^2) (fun p hp => (hS p hp).2) (fun _ _ => by positivity) hw hinc hw0
    (continuousOn_const.div continuousOn_id (fun t ht => by linarith [ht.1]))
    (fun t ht => one_div_nonneg.mpr (ha0.le.trans ht.1))
  have ht (x : ℝ) (hx : x ∈ Set.Icc a b) :
      (∑ p ∈ S.filter (fun (p:ℕ) => x ≤ log (p:ℝ)/L),1/(p:ℝ)) ≤
        (∫ t in x..b, 1/t) + 1/L^2 := by
    rw [integral_one_div_of_pos (ha0.trans_le hx.1) (ha0.trans_le hab)]
    apply harmonic_closed hpsi hL (ha.trans hx.1) hx.2
    intro p hp
    obtain ⟨hmem,hx'⟩ := mem_filter.mp hp
    exact ⟨(hS p hmem).1,hx',(hS p hmem).2.2⟩
  simpa only [div_eq_mul_inv,one_mul,mul_comm (L^2)⁻¹] using h ht

/-- The inner reciprocal-prime bound, allowing equality at the enlarged
square-root endpoint, for the smaller prime r in an ordered product rs. -/
theorem inner_prime_sum (hpsi : IntegratedPsiBound) {L u : ℝ} (hL : 4600 ≤ L)
    (hu : u ∈ Set.Icc 0.089 (1/3)) (S : Finset ℕ)
    (hS : ∀ r ∈ S, r.Prime ∧ log r/L ∈ Set.Icc (1/3) ((1-u)/2+log 1.0001/(2*L))) :
    (∑ r ∈ S, (1/(1-u-log r/L))/(r:ℝ)) ≤
      log (2-3*u)/(1-u) + (6*log 1.0001/L+8/L^2) := by
  let c := (1-u)/2
  let d := c+log 1.0001/(2*L)
  have hL0 : 0 < L := by linarith
  have hlog : (0:ℝ) < log 1.0001 := log_pos (by norm_num)
  have hlog' : log 1.0001 ≤ 0.0001 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.0001)]
  have hdif : log 1.0001/(2*L) ≤ 0.01 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hc : (1/3:ℝ) ≤ c := by unfold c; linarith [hu.2]
  have hcd : c ≤ d := by dsimp [d]; exact le_add_of_nonneg_right (by positivity)
  have hden (x : ℝ) (hx : x ≤ d) : 1/4 ≤ 1-u-x := by dsimp [d,c] at hx; linarith [hu.2]
  have hw : ContinuousOn (fun x : ℝ => 1/(1-u-x)) (Set.Icc (1/3) d) :=
    continuousOn_const.div (by fun_prop) (fun x hx => by linarith [hden x hx.2])
  have hsum := monotone_closed hpsi hL (by norm_num) (hc.trans hcd) S hS
    (fun v => 1/(1-u-v)) hw (fun x hx y hy hxy =>
      one_div_le_one_div_of_le (by linarith [hden y hy.2]) (by linarith))
    (one_div_nonneg.mpr (by linarith [hu.2]))
  have hker : ContinuousOn (fun x : ℝ => (1/(1-u-x))/x) (Set.Icc (1/3) d) :=
    hw.div continuousOn_id (fun x hx => by linarith [hx.1])
  have hInt {s t : ℝ} (hs : 1/3 ≤ s) (hst : s ≤ t) (ht : t ≤ d) :
      IntervalIntegrable (fun x : ℝ => (1/(1-u-x))/x) MeasureTheory.volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hst]
    exact hker.mono (Set.Icc_subset_Icc hs ht)
  have hext := intervalIntegral.integral_mono_on hcd (hInt hc hcd le_rfl)
    (g:=fun _ => (12:ℝ)) intervalIntegrable_const (fun x hx => by
      apply (div_le_iff₀ (by linarith [hx.1])).mpr
      have hw' : 1/(1-u-x) ≤ 4 := (div_le_iff₀ (by linarith [hden x hx.2])).mpr (by linarith [hden x hx.2])
      linarith [hx.1])
  rw [intervalIntegral.integral_const,smul_eq_mul] at hext
  have hbase := SwitchedIntegral.inner_integral (L:=1) (by norm_num) hu.2
  simp only [one_mul] at hbase
  have hint : (∫ v in (1/3:ℝ)..c, (1/(1-u-v))/v) = log (2-3*u)/(1-u) := by
    rw [←hbase]
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [div_div,mul_comm (1-u-v) v]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt le_rfl hc hcd) (hInt hc hcd le_rfl)
  rw [hint] at hadd
  have h4 : 1/(1-u-d) ≤ 4 := (div_le_iff₀ (by linarith [hden d le_rfl])).mpr (by linarith [hden d le_rfl])
  have h4' := div_le_div_of_nonneg_right h4 (sq_nonneg L)
  have hdiff : (d-c)*12 = 6*log 1.0001/L := by dsimp [d]; ring
  rw [hdiff] at hext
  apply hsum.trans
  rw [←hadd]
  linarith only [hext,h4',div_le_div_of_nonneg_right (by norm_num : (4:ℝ)≤8) (sq_nonneg L)]

/-- The weighted outer q sum and the additive contribution per q, in
the enlarged switched rectangles. -/
theorem outer_prime_sum (hpsi : IntegratedPsiBound) {L : ℝ} (hL : 4600 ≤ L) :
    (∑ q ∈ primeInterval (exp (0.089*L)) (exp ((1/3)*L)),
      (log (2-3*(log q/L))/(1-log q/L)+(6*log 1.0001/L+8/L^2))/(q:ℝ)) ≤
    (∫ u in (0.089:ℝ)..(1/3:ℝ), log (2-3*u)/(u*(1-u))) + 2/L^2 +
       (log ((1/3)/0.089)+2/L^2)*(6*log 1.0001/L+8/L^2) := by
  let w := fun u : ℝ => log (2-3*u)/(1-u)
  let e := 6*log 1.0001/L+8/L^2
  have hsub : Set.Icc (0.089:ℝ) (1/3) ⊆ Set.Icc 0 (1/3) := Set.Icc_subset_Icc (by norm_num) le_rfl
  have hcont : ContinuousOn w (Set.Icc 0.089 (1/3)) := by
    apply ContinuousOn.div
    · exact ContinuousOn.log (by fun_prop) (fun x hx => by linarith [hx.2])
    · fun_prop
    · intro x hx; linarith [hx.2]
  have hanti := SwitchedIntegral.outer_weight_antitone.mono hsub
  have hsum := antitone_prime_sum hpsi hL (a:=0.089) (b:=1/3) le_rfl (by norm_num)
    w hcont hanti (SwitchedIntegral.outer_weight_range ⟨by norm_num,le_rfl⟩).1
  have hh := scaled_harmonic hpsi hL (a:=0.089) (b:=1/3) le_rfl (by norm_num)
  have hw : w 0.089 ≤ 1 := (SwitchedIntegral.outer_weight_range ⟨by norm_num,by norm_num⟩).2
  have hLog := log_pos (by norm_num : (1:ℝ) < 1.0001)
  have hL0 : 0 < L := by linarith
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hsame : (fun u : ℝ => w u/u) = fun u => log (2-3*u)/(u*(1-u)) := by
    funext u; dsimp [w]; rw [div_div,mul_comm (1-u) u]
  rw [hsame] at hsum
  change (∑ q ∈ primeInterval (exp (0.089*L)) (exp ((1/3)*L)), (w (log q/L)+e)/(q:ℝ)) ≤ _
  simp_rw [add_div,show ∀ q:ℕ, e/(q:ℝ) = (1/(q:ℝ))*e by intro q; ring]
  rw [sum_add_distrib,←sum_mul]
  change _ ≤ _ + _ + (log ((1/3)/0.089)+2/L^2)*e
  have h12 := div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤2) (sq_nonneg L)
  apply add_le_add
  · exact hsum.trans (add_le_add le_rfl ((div_le_div_of_nonneg_right hw (sq_nonneg L)).trans h12))
  · exact mul_le_mul_of_nonneg_right (hh.trans (add_le_add le_rfl h12)) he

end ChenSections.UpperBranchSwitched
