import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Numerical evaluation of the integrated Fourier envelopes for the two
actual trapezoidal windows. All logarithms are bounded above by rational
Taylor lower bounds for the exponential. -/

namespace ChenSections.LowerSwitchedProofLongNumerics

open Real
noncomputable section

def plateauEnd (l : ℝ) := 43-l-243/16+0.1
def massCap (l : ℝ) := log (plateauEnd l/(243/16)) + 0.1/(2*(243/16-0.1))+1/(2*plateauEnd l)
def risingMass : ℝ := 1/(243/16)
def fallingMass (l : ℝ) := 1/plateauEnd l
def plateauMass (l : ℝ) := risingMass-fallingMass l
def risingDecay : ℝ := 2/(0.1*(243/16-0.1))
def fallingDecay (l : ℝ) := 2*(plateauEnd l+1)/(plateauEnd l)^2
def plateauDecay : ℝ := 2/(243/16)^2
def tailIntegral (T c d : ℝ) := c*(1+log (d/(c*T)))
def tailLogIntegral (T c d : ℝ) := c*(1+log (d/(c*T))+log (d/(c*T))^2/2)
def fullIntegral (l T : ℝ) := massCap l*T+tailIntegral T risingMass risingDecay+
  tailIntegral T (fallingMass l) (fallingDecay l)+tailIntegral T (plateauMass l) plateauDecay
def fullLogIntegral (l T : ℝ) := fullIntegral l T * log (1+(T+2)/4) +
  tailLogIntegral T risingMass risingDecay+tailLogIntegral T (fallingMass l) (fallingDecay l)+
  tailLogIntegral T (plateauMass l) plateauDecay

set_option maxHeartbeats 1000000 in
private theorem log_upper {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (h : x ≤ ∑ k ∈ Finset.range 22, y^k/(k.factorial:ℝ)) : log x ≤ y :=
  (log_le_iff_le_exp hx).mpr (h.trans (sum_le_exp_of_nonneg hy 22))

local macro "log_bound" : tactic => `(tactic|
  exact log_upper (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ,Nat.factorial]))

theorem log_three_halves : log ((3:ℝ)/2) ≤ 0.406 := by log_bound

private theorem tail_bounds {T c d s : ℝ} (hc : 0 ≤ c) (hr : 1 ≤ d/(c*T)) (hs : log (d/(c*T)) ≤ s) :
    tailIntegral T c d ≤ c*(1+s) ∧ tailLogIntegral T c d ≤ c*(1+s+s^2/2) := by
  have h := log_nonneg hr
  have h₂ := pow_le_pow_left₀ h hs 2
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) hc,mul_le_mul_of_nonneg_left (by linarith) hc⟩

private theorem evaluate {l T H s₁ s₂ s₃ w I J : ℝ} (hT : 0 ≤ T)
    (hH : massCap l ≤ H) (hc₁ : 0 ≤ risingMass) (hc₂ : 0 ≤ fallingMass l) (hc₃ : 0 ≤ plateauMass l)
    (hr₁ : 1 ≤ risingDecay/(risingMass*T)) (hr₂ : 1 ≤ fallingDecay l/(fallingMass l*T))
    (hr₃ : 1 ≤ plateauDecay/(plateauMass l*T))
    (hs₁ : log (risingDecay/(risingMass*T)) ≤ s₁) (hs₂ : log (fallingDecay l/(fallingMass l*T)) ≤ s₂)
    (hs₃ : log (plateauDecay/(plateauMass l*T)) ≤ s₃) (hw : log (1+(T+2)/4) ≤ w)
    (hI : H*T + risingMass*(1+s₁)+fallingMass l*(1+s₂)+plateauMass l*(1+s₃) ≤ I)
    (hIp : 0 ≤ I)
    (hJ : I*w + risingMass*(1+s₁+s₁^2/2)+fallingMass l*(1+s₂+s₂^2/2)+plateauMass l*(1+s₃+s₃^2/2) ≤ J) :
    fullIntegral l T ≤ I ∧ fullLogIntegral l T ≤ J := by
  obtain ⟨h₁,j₁⟩ := tail_bounds hc₁ hr₁ hs₁
  obtain ⟨h₂,j₂⟩ := tail_bounds hc₂ hr₂ hs₂
  obtain ⟨h₃,j₃⟩ := tail_bounds hc₃ hr₃ hs₃
  have hh := mul_le_mul_of_nonneg_right hH hT
  have hi : fullIntegral l T ≤ I := by unfold fullIntegral; linarith only [hh,h₁,h₂,h₃,hI]
  have hpos : 0 ≤ log (1+(T+2)/4) := log_nonneg (by linarith)
  have hj := mul_le_mul hi hw hpos hIp
  exact ⟨hi,by unfold fullLogIntegral; linarith only [hj,j₁,j₂,j₃,hJ]⟩

set_option maxHeartbeats 8000000 in
theorem integrated_windows :
    (massCap (65/16) ≤ 0.47560 ∧ fullIntegral (65/16) 0.277 ≤ 0.6370 ∧
      fullLogIntegral (65/16) 0.277 ≤ 1.485) ∧
    (massCap 9 ≤ 0.24911 ∧ fullIntegral 9 0.529 ≤ 0.5795 ∧
      fullLogIntegral 9 0.529 ≤ 1.220) := by
  have h₁ : log ((23.85:ℝ)/(243/16)) ≤ 0.45132 := by log_bound
  have h₂ : log ((18.9125:ℝ)/(243/16)) ≤ 0.219355 := by log_bound
  have H₁ : massCap (65/16) ≤ 0.47560 := by
    norm_num [massCap,plateauEnd] at h₁ ⊢; linarith
  have H₂ : massCap 9 ≤ 0.24911 := by
    norm_num [massCap,plateauEnd] at h₂ ⊢; linarith
  constructor
  · refine ⟨H₁,evaluate (s₁:=4.287) (s₂:=2.0181) (s₃:=0.2693) (w:=0.45061) (by norm_num) H₁
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) ?_⟩ <;>
      norm_num [risingMass,fallingMass,plateauMass,risingDecay,fallingDecay,plateauDecay,plateauEnd] <;> log_bound
  · refine ⟨H₂,evaluate (s₁:=3.6392) (s₂:=1.3815) (s₃:=0.2343) (w:=0.48997) (by norm_num) H₂
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) ?_⟩ <;>
      norm_num [risingMass,fallingMass,plateauMass,risingDecay,fallingDecay,plateauDecay,plateauEnd] <;> log_bound

end
end ChenSections.LowerSwitchedProofLongNumerics
