import ChenSections.Section4SpectralZetaRatio
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace ChenSections.Section4Spectrum
open Real Set Finset MeasureTheory
open scoped Interval
noncomputable section
set_option maxHeartbeats 900000

def logWeight (σ x : ℝ) := log x*x^(-σ)
def remainingLog (σ x : ℝ) := x^(1-σ)*(log x/(σ-1)+1/(σ-1)^2)

theorem logWeight_deriv (σ x : ℝ) (hx : 0<x) :
    HasDerivAt (logWeight σ) (x^(-σ-1)*(1-σ*log x)) x := by
  have he := (Real.hasDerivAt_log hx.ne').mul (Real.hasDerivAt_rpow_const (p:=-σ) (Or.inl hx.ne'))
  convert he using 1
  · rfl
  · rw [Real.rpow_sub hx,Real.rpow_one]
    ring

theorem logWeight_antitone {σ : ℝ} (hs : 1<σ) :
    AntitoneOn (logWeight σ) (Ici 64) := by
  have hd (x : ℝ) (hx : x∈Ici (64:ℝ)) := logWeight_deriv σ x (by linarith [show 64≤x from hx])
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  intro x hx
  have hx' : (64:ℝ)≤x := interior_subset hx
  have hl : 1≤log x := (Real.le_log_iff_exp_le (by linarith)).mpr
    (le_trans Real.exp_one_lt_three.le (by linarith))
  rw [(hd x hx').deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by linarith) _)
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr hl)])

theorem remainingLog_deriv {σ x : ℝ} (hs : 1<σ) (hx : 0<x) :
    HasDerivAt (fun t => -remainingLog σ t) (logWeight σ x) x := by
  have hd := ((Real.hasDerivAt_rpow_const (p:=1-σ) (Or.inl hx.ne')).mul
    (((Real.hasDerivAt_log hx.ne').div_const (σ-1)).add_const (1/(σ-1)^2))).neg
  convert hd using 1
  · rfl
  · unfold logWeight
    rw [show 1-σ-1= -σ by ring,show 1-σ= -σ+1 by ring,Real.rpow_add hx,Real.rpow_one]
    field_simp [hx.ne',show σ-1≠0 by linarith]
    ring

private theorem log_integral_upper {σ : ℝ} (hs : 1<σ) (n : ℕ) :
    (∑ j∈range n,logWeight σ ((65+j:ℕ):ℝ)) ≤ remainingLog σ 64 := by
  have ha : (64:ℝ)≤64+n := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hm := AntitoneOn.sum_le_integral (x₀:=(64:ℝ)) (a:=n)
    ((logWeight_antitone hs).mono (show Icc (64:ℝ) (64+n) ⊆ Ici (64:ℝ) from fun _ h => h.1))
  have hn (x : ℝ) (hx : x ∈ uIcc (64:ℝ) (64+n)) : 0<x := by
    rw [uIcc_of_le ha] at hx
    linarith [hx.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => remainingLog_deriv hs (hn x hx))
    (show ContinuousOn (logWeight σ) (uIcc (64:ℝ) (64+n)) from
      fun x hx => (logWeight_deriv σ x (hn x hx)).continuousAt.continuousWithinAt).intervalIntegrable] at hm
  have hnon : 0≤remainingLog σ (64+n) := by
    unfold remainingLog
    have hlog := Real.log_nonneg (show (1:ℝ)≤64+n by linarith)
    have hds := sub_pos.mpr hs
    positivity
  have hchange (j : ℕ) : (64:ℝ)+↑(j+1:ℕ)=↑(65+j:ℕ) := by push_cast; ring
  simp_rw [hchange] at hm
  linarith

def logarithmCeiling (σ : ℝ) : ℝ :=
  (∑ n∈range 65,log n/(n:ℝ)^σ) + (64:ℝ)^(1-σ)*(log 64/(σ-1)+1/(σ-1)^2)

theorem log_numerator_cut {σ : ℝ} (hs : 1<σ) :
    realDirichletSeries (fun n => log n) σ ≤ logarithmCeiling σ := by
  have hnon (n : ℕ) : 0≤log n/(n:ℝ)^σ := div_nonneg (log_natCast_nonneg n) (rpow_nonneg (Nat.cast_nonneg _) _)
  have ht : 0≤remainingLog σ 64 := by
    unfold remainingLog
    have hs' := sub_pos.mpr hs
    have hlog := log_nonneg (show (1:ℝ)≤64 by norm_num)
    positivity
  apply Real.tsum_le_of_sum_range_le hnon
  intro n
  by_cases hn : n≤65
  · exact (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ => hnon i)).trans
      (le_add_of_nonneg_right ht)
  · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hn)
    rw [hm,sum_range_add]
    apply add_le_add le_rfl
    simpa only [logWeight,Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv,remainingLog] using log_integral_upper hs m

def zetaFloor (σ : ℝ) : ℝ :=
  (∑ n∈range 65,1/(n:ℝ)^σ)+(65:ℝ)^(1-σ)/(σ-1)

theorem zeta_denominator_cut {σ : ℝ} (hs : 1<σ) :
    zetaFloor σ ≤ realDirichletSeries (fun _ => 1) σ := by
  have hs' : Summable (fun n : ℕ => (n:ℝ)^(-σ)) := summable_nat_rpow.mpr (by linarith)
  have hanti : AntitoneOn (fun x : ℝ => x^(-σ)) (Ici (65:ℝ)) :=
    fun x hx _ _ h => rpow_le_rpow_of_nonpos (by linarith [show 65≤x from hx]) h (by linarith)
  have hi := AntitoneOn.integral_le_tsum_comp_add (f:=fun x : ℝ => x^(-σ)) 65 (by simpa using hanti) hs'
    (fun t ht => rpow_nonneg (by linarith [show (65:ℝ)<t by simpa using ht]) _)
  rw [integral_Ioi_rpow_of_lt (by linarith : -σ < -1) (by norm_num)] at hi
  have he : -(65:ℝ)^(-σ+1)/(-σ+1)=(65:ℝ)^(1-σ)/(σ-1) := by
    rw [show -σ+1=1-σ by ring,show 1-σ=-(σ-1) by ring,neg_div_neg_eq]
  norm_num only [Nat.cast_ofNat] at hi
  rw [he] at hi
  have hterm (n : ℕ) : 1/(n:ℝ)^σ=(n:ℝ)^(-σ) := by rw [Real.rpow_neg (Nat.cast_nonneg _),one_div]
  rw [realDirichletSeries,zetaFloor]
  simp_rw [hterm]
  rw [←hs'.sum_add_tsum_nat_add 65]
  exact add_le_add le_rfl hi

theorem finite_euler_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : ‖logDeriv χ.LFunction s‖ ≤ logarithmCeiling s.re/zetaFloor s.re := by
  have hf : 0<zetaFloor s.re := by
    unfold zetaFloor
    have h := sub_pos.mpr hs
    positivity
  have hn : 0≤logarithmCeiling s.re := (tsum_nonneg (fun n : ℕ => div_nonneg
    (log_natCast_nonneg n) (rpow_nonneg (Nat.cast_nonneg _) _))).trans (log_numerator_cut hs)
  exact (logDeriv_positive_ratio χ hs).trans (div_le_div₀ hn (log_numerator_cut hs) hf (zeta_denominator_cut hs))

end
end ChenSections.Section4Spectrum
