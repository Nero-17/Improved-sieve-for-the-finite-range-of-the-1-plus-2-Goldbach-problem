import ChenSections.DirichletWindowFormulaMollifier

namespace ChenSections.DirichletWindowFormula
open MeasureTheory Complex Filter Set Zeta23
open scoped Topology
noncomputable section

def primeTerm (c : ℕ → ℂ) (k : ℝ → ℂ) (n : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ):ℂ) *
    (c n * k (Real.log n) + (starRingEnd ℂ) (c n) * k (-Real.log n))

theorem prime_tendsto (c : ℕ → ℂ) {k : ℝ → ℂ} (hk : Continuous k)
    (hkc : HasCompactSupport k) :
    Tendsto (fun j => ∑' n : ℕ, primeTerm c (smooth k j) n)
      atTop (𝓝 (∑' n : ℕ, primeTerm c k n)) := by
  classical
  obtain ⟨R,hR⟩ := hkc.isBounded.subset_closedBall (0:ℝ)
  have hb (u : ℝ) (hu : k u ≠ 0) : |u| ≤ R := by
    have := hR (subset_tsupport k hu)
    simpa [Metric.mem_closedBall,Real.dist_eq] using this
  let N := ⌈Real.exp (R+1)⌉₊+1
  have hlog (n : ℕ) (hn : n ∉ Finset.range N) : R+1 < Real.log n := by
    have hnm : ⌈Real.exp (R+1)⌉₊ < n := by
      simp only [Finset.mem_range,not_lt,N] at hn
      omega
    have he : Real.exp (R+1) < n :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast hnm)
    exact (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans he)).2 he
  have htrunc (f : ℝ → ℂ) (hf : ∀ u, f u ≠ 0 → |u| ≤ R+1) :
      ∑' n : ℕ, primeTerm c f n = ∑ n ∈ Finset.range N, primeTerm c f n := by
    apply tsum_eq_sum
    intro n hn
    have h := hlog n hn
    have hh (u : ℝ) (hu : R+1 < |u|) : f u = 0 := by
      by_contra hp
      exact (hf u hp).not_gt hu
    have ha : R+1 < |Real.log n| := h.trans_le (le_abs_self _)
    simp [primeTerm,hh _ ha,hh _ (by simpa using ha : R+1 < |-Real.log n|)]
  rw [htrunc k (fun u hu => (hb u hu).trans (by linarith))]
  simp_rw [htrunc (smooth k _) (smooth_support hb _)]
  apply tendsto_finsetSum
  intro n _
  exact tendsto_const_nhds.mul
    ((tendsto_const_nhds.mul (smooth_tendsto hk _)).add
      (tendsto_const_nhds.mul (smooth_tendsto hk _)))

end
end ChenSections.DirichletWindowFormula
