import ChenSections.UpperMassProofGammaLimit
import ChenSections.SharedAnalysis
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.Module.Cardinality

namespace ChenSections.GammaEstimate
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology

theorem digamma_analyticAt {w : ℂ} (hw : 0 < w.re) : AnalyticAt ℂ Complex.digamma w := by
  have hn {z : ℂ} (hz : 0 < z.re) : ∀ m : ℕ, z ≠ -(m:ℂ) := by
    intro m he
    rw [he] at hz
    simp only [Complex.neg_re,Complex.natCast_re] at hz
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticAt ℂ Complex.Gamma w := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hopen.mem_nhds hw] with z hz using Complex.differentiableAt_Gamma z (hn hz)
  have he : Complex.digamma = fun z => deriv Complex.Gamma z / Complex.Gamma z := by
    funext z
    rw [Complex.digamma_def,logDeriv_apply]
  rw [he]
  exact
    hA.deriv.div hA (Complex.Gamma_ne_zero (hn hw))

private theorem digamma_continuousAt {w : ℂ} (hw : 0 < w.re) : ContinuousAt Complex.digamma w :=
  (digamma_analyticAt hw).continuousAt

/-- Complex digamma with the full 1/12 remainder. Continuity fills the
positive integers excluded by the Weierstrass partial-fraction formula. -/
theorem digamma_uniform_bound {w : ℂ} (hw : 0 < w.re) :
    ‖Complex.log w - Complex.digamma w - 1/(2*w)‖ ≤ 1/(12*w.re^2) := by
  have hD : Dense Complex.integerComplement := (Set.countable_range (fun n : ℤ => (n:ℂ))).dense_compl ℂ
  have : (𝓝[Complex.integerComplement] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hD w)
  have hfun : ContinuousAt (fun z : ℂ => ‖Complex.log z - Complex.digamma z - 1/(2*z)‖) w := by
    have hc := (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).continuousAt
    have hw0 : w ≠ 0 := fun h => by simp [h] at hw
    exact ((hc.sub (digamma_continuousAt hw)).sub
      (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hw0))).norm
  have hr : ContinuousAt (fun z : ℂ => 1/(12*z.re^2)) w := by fun_prop (disch := positivity)
  apply le_of_tendsto_of_tendsto (b := 𝓝[Complex.integerComplement] w) hfun.continuousWithinAt.tendsto hr.continuousWithinAt.tendsto
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hw)] with z hz hpos
  exact digamma_error_bound hpos hz

theorem digamma_re_upper {w : ℂ} (hw : 0 < w.re) :
    (Complex.digamma w).re ≤ Real.log ‖w‖ + 1/(12*w.re^2) := by
  have hn := neg_le_abs (Complex.log w - Complex.digamma w - 1/(2*w)).re
  have hnum := (Complex.abs_re_le_norm (Complex.log w - Complex.digamma w - 1/(2*w))).trans
    (digamma_uniform_bound hw)
  have hsign : 0 ≤ (1/(2*w)).re := by
    rw [one_div,Complex.inv_re]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    simp [Complex.mul_re]; linarith
  simp only [Complex.sub_re,Complex.log_re] at hn hnum
  linarith

theorem height_digamma {σ : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 3) (κ : ℕ) (hκ : κ ≤ 1) (v : ℝ) :
    let w : ℂ := ⟨(σ+κ)/2,v/2⟩
    (Complex.digamma w).re ≤ Real.log ((|v|+4)/2) + 1/(3*σ^2) := by
  dsimp only
  let w : ℂ := ⟨(σ+κ)/2,v/2⟩
  have hk : (κ:ℝ) ≤ 1 := by exact_mod_cast hκ
  have hw : 0 < w.re := by change 0 < (σ+κ)/2; positivity
  have ht := digamma_re_upper hw
  have hnorm : ‖w‖ ≤ (|v|+4)/2 := by
    have h := Complex.norm_le_abs_re_add_abs_im w
    change ‖w‖ ≤ |(σ+κ)/2| + |v/2| at h
    rw [abs_of_pos hw,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)] at h
    dsimp only [w] at h
    linarith
  have wne : w ≠ 0 := fun h => by simp [h] at hw
  have hlog := Real.log_le_log (norm_pos_iff.mpr wne) hnorm
  have hdom : 3*σ^2 ≤ 12*w.re^2 := by
    change 3*σ^2 ≤ 12*((σ+κ)/2)^2
    nlinarith [mul_nonneg (show 0 ≤ σ by linarith) (Nat.cast_nonneg (α:=ℝ) κ),
      sq_nonneg (κ:ℝ)]
  exact ht.trans (add_le_add hlog (one_div_le_one_div_of_le (by positivity) hdom))

theorem real_digamma_upper {a : ℝ} (ha : 0 < a) :
    (Complex.digamma (a:ℂ)).re ≤ Real.log a - 1/(2*a) := by
  let U : Set ℝ := (Set.range (fun m : ℤ => (m:ℝ)))ᶜ
  have hD : Dense U := (Set.countable_range (fun m : ℤ => (m:ℝ))).dense_compl ℝ
  have : (𝓝[U] a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hD a)
  have hl : ContinuousAt (fun y : ℝ => (Complex.digamma (y:ℂ)).re) a :=
    Complex.continuous_re.continuousAt.comp ((digamma_continuousAt (w:=a) ha).comp
      Complex.continuous_ofReal.continuousAt)
  have hr : ContinuousAt (fun y : ℝ => Real.log y - 1/(2*y)) a := by fun_prop (disch := positivity)
  apply le_of_tendsto_of_tendsto (b:=𝓝[U] a) hl.continuousWithinAt.tendsto hr.continuousWithinAt.tendsto
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)] with y hy hy0
  apply real_digamma_le hy0
  rintro ⟨m,he⟩
  exact hy ⟨m,by simpa only [Complex.intCast_re,Complex.ofReal_re] using congrArg Complex.re he⟩

theorem real_digamma_deriv_pos {a : ℝ} (ha : 0 < a) :
    0 < deriv (fun y : ℝ => (Complex.digamma (y:ℂ)).re) a := by
  let U : Set ℝ := (Set.range (fun m : ℤ => (m:ℝ)))ᶜ
  have hD : Dense U := (Set.countable_range (fun m : ℤ => (m:ℝ))).dense_compl ℝ
  have : (𝓝[U] a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hD a)
  have hA := digamma_analyticAt (w:=a) ha
  have hr : ContinuousAt (fun y : ℝ => (deriv Complex.digamma (y:ℂ)).re) a :=
    Complex.continuous_re.continuousAt.comp (hA.deriv.continuousAt.comp Complex.continuous_ofReal.continuousAt)
  have hl : ContinuousAt (fun y : ℝ => 1/y^2) a := by fun_prop (disch := positivity)
  have hbound : 1/a^2 ≤ (deriv Complex.digamma (a:ℂ)).re := by
    apply le_of_tendsto_of_tendsto (b:=𝓝[U] a) hl.continuousWithinAt.tendsto hr.continuousWithinAt.tendsto
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hm : (y:ℂ) ∈ Complex.integerComplement := by
      rintro ⟨m,he⟩
      exact hy ⟨m,by simpa only [Complex.intCast_re,Complex.ofReal_re] using congrArg Complex.re he⟩
    have hc := (Zeta23.Stirling.hasSum_trigamma hm).map Complex.reCLM Complex.continuous_re
    have hsum : HasSum (fun n : ℕ => 1/(y+n)^2) (deriv Complex.digamma (y:ℂ)).re := by
      refine hc.congr_fun (fun n => ?_)
      symm
      change (1/((y:ℂ)+n)^2).re = 1/(y+n)^2
      rw [← show ((1/(y+n)^2:ℝ):ℂ) = 1/((y:ℂ)+n)^2 by push_cast; rfl,Complex.ofReal_re]
    have h := hsum.summable.sum_le_tsum ({0} : Finset ℕ) (fun n _ => by positivity)
    simpa only [hsum.tsum_eq,Finset.sum_singleton,Nat.cast_zero,add_zero] using h
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt a hA.differentiableAt.hasDerivAt.comp_ofReal
  change HasDerivAt (fun y : ℝ => (Complex.digamma (y:ℂ)).re) (deriv Complex.digamma (a:ℂ)).re a at hd
  rw [hd.deriv]
  exact (show 0 < 1/a^2 by positivity).trans_le hbound

theorem archimedean_243_bound (κ : ℕ) (hκ : κ ≤ 1) :
    ((Complex.digamma (((243/100:ℝ)+κ)/2:ℂ)).re - Real.log Real.pi)/2 ≤
      (1/2:ℝ) * Real.log (343/628) - 1/(2*(343/100)) := by
  let a : ℝ := ((243/100:ℝ)+κ)/2
  have hk : (κ:ℝ) ≤ 1 := by exact_mod_cast hκ
  have hpos : 0 < a := by unfold a; positivity
  have hupp : a ≤ 343/200 := by dsimp [a]; linarith
  have hpsi := real_digamma_upper hpos
  have hratio : a/Real.pi ≤ 343/628 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d2])
  have hlog := Real.log_le_log (div_pos hpos Real.pi_pos) hratio
  rw [Real.log_div hpos.ne' Real.pi_ne_zero] at hlog
  have hinv : 1/(343/100:ℝ) ≤ 1/(2*a) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have he : (((243/100:ℝ)+κ)/2:ℂ) = (a:ℂ) := by dsimp [a]; push_cast; ring
  rw [he]
  linarith

theorem archimedean_243 (κ : ℕ) (hκ : κ ≤ 1) :
    ((Complex.digamma (((243/100:ℝ)+κ)/2:ℂ)).re - Real.log Real.pi)/2 < -(448/1000) :=
  (archimedean_243_bound κ hκ).trans_lt SharedAnalysis.archimedeanConstant

/-- The Gamma contribution and the Euler-product upper input combine into
the explicit height-dependent constant in the manuscript's Poisson bound. -/
theorem poissonArchimedeanBound {σ : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 3) (κ : ℕ)
    (hκ : κ ≤ 1) (v f D : ℝ) (hf : 0 < f) :
    let w : ℂ := ⟨(σ+κ)/2,v/2⟩
    (Real.log (f/Real.pi) + (Complex.digamma w).re)/2 + D ≤
       (Real.log (f*(|v|+4)) + max 0 (2*D + 1/(3*σ^2)-Real.log 6.28))/2 := by
  dsimp only
  have hd := height_digamma hσ hσ' κ hκ v
  dsimp only at hd
  have hv : 0 < |v|+4 := by positivity
  have hπ : Real.log 6.28 ≤ Real.log (2*Real.pi) :=
    Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_d2])
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero] at hπ
  rw [Real.log_div hv.ne' (by norm_num : (2:ℝ)≠0)] at hd
  rw [Real.log_div hf.ne' Real.pi_ne_zero,Real.log_mul hf.ne' hv.ne']
  linarith [le_max_right (0:ℝ) (2*D+1/(3*σ^2)-Real.log 6.28)]

end
end ChenSections.GammaEstimate
