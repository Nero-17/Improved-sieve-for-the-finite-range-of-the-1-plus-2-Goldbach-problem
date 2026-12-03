import ChenSections.LowerSwitchedProof
import ChenSections.LowerSwitchedProofLongNumerics

/-! Explicit branches and compact support of the actual extended long window
divided by the logarithmic variable. -/

namespace ChenSections.LowerSwitchedProofFourierShape
open LowerSwitchedProof LowerSwitchedProofLongNumerics Set Filter
open scoped Topology
noncomputable section

def weight (l u : ℝ) := longWindow l u/u

theorem below {l u : ℝ} (h : u ≤ 15.0875) : longWindow l u = 0 := by
  unfold longWindow
  have hx : (u-(243/16-0.1))/0.1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (h.trans_eq (by norm_num))) (by norm_num)
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans hx))

theorem above {l u : ℝ} (h : plateauEnd l+1 ≤ u) : longWindow l u = 0 := by
  unfold longWindow
  unfold plateauEnd at h
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))

theorem rising {l u : ℝ} (hB : 243/16 ≤ plateauEnd l) (hu : u ∈ Icc (15.0875:ℝ) (243/16)) :
    weight l u = 10-10*15.0875/u := by
  have hu₀ : 0 < u := by linarith [hu.1]
  have he : (u-(243/16-0.1))/0.1 ≤ 1 := (div_le_iff₀ (by norm_num)).mpr (by linarith [hu.2])
  have h₁ : (u-(243/16-0.1))/0.1 ≤ 43-l-243/16+0.1+1-u := by
    unfold plateauEnd at hB; linarith [hu.2]
  have h₂ : 0 ≤ (u-(243/16-0.1))/0.1 := div_nonneg (by linarith [hu.1]) (by norm_num)
  rw [weight,longWindow,min_eq_left h₁,min_eq_right he,max_eq_right h₂]
  field_simp [hu₀.ne'] <;> ring

theorem flat {l u : ℝ} (hu : u ∈ Icc (243/16:ℝ) (plateauEnd l)) :
    weight l u = 1/u := by rw [weight,window_on_plateau hu.1 hu.2]

theorem falling {l u : ℝ} (hB : 243/16 ≤ plateauEnd l) (hu : u ∈ Icc (plateauEnd l) (plateauEnd l+1)) :
    weight l u = (plateauEnd l+1)/u-1 := by
  have hu₀ : 0 < u := by linarith [hu.1]
  have h₁ : plateauEnd l+1-u ≤ (u-(243/16-0.1))/0.1 := (le_div_iff₀ (by norm_num)).mpr (by linarith [hu.1])
  have h₂ : plateauEnd l+1-u ≤ 1 := by linarith [hu.1]
  have h₃ : 0 ≤ plateauEnd l+1-u := by linarith [hu.2]
  unfold weight longWindow
  change max 0 (min 1 (min _ (plateauEnd l+1-u)))/u = _
  rw [min_eq_right h₁,min_eq_right h₂,max_eq_right h₃]
  field_simp [hu₀.ne'] <;> ring

theorem weight_continuous (l : ℝ) : Continuous (weight l) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  by_cases hu : u=0
  · subst u
    have he : weight l =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
      filter_upwards [gt_mem_nhds (show (0:ℝ)<15.0875 by norm_num)] with x hx
      simp [weight,below hx.le]
    exact (continuousAt_congr he).mpr continuousAt_const
  · unfold weight longWindow
    fun_prop (disch := assumption)

theorem weight_compact (l : ℝ) : HasCompactSupport (weight l) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(15.0875:ℝ)) (b:=plateauEnd l+1))
  intro u hu
  by_contra h
  apply hu
  change ¬ (15.0875 ≤ u ∧ u ≤ plateauEnd l+1) at h
  rcases not_and_or.mp h with h | h
  · simp [weight,below (le_of_not_ge h)]
  · simp [weight,above (le_of_not_ge h)]

theorem weight_support (l : ℝ) :
    Function.support (weight l) ⊆ Set.Icc 15.0875 (plateauEnd l+1) := by
  intro u hu
  constructor
  · by_contra! h
    exact hu (by simp [weight,below h.le])
  · by_contra! h
    exact hu (by simp [weight,above h.le])

theorem weight_bounds (l u : ℝ) : 0 ≤ weight l u ∧ weight l u ≤ 1/15.0875 := by
  by_cases hu : u ≤ 15.0875
  · norm_num [weight,below hu]
  · have hp : (15.0875:ℝ) < u := lt_of_not_ge hu
    have hpos : 0 < u := by linarith
    have hg0 : 0 ≤ longWindow l u := le_max_left _ _
    have hg1 : longWindow l u ≤ 1 := max_le zero_le_one (min_le_left _ _)
    exact ⟨div_nonneg hg0 hpos.le,(div_le_div_of_nonneg_right hg1 hpos.le).trans
      (one_div_le_one_div_of_le (by norm_num) hp.le)⟩

end
end ChenSections.LowerSwitchedProofFourierShape
