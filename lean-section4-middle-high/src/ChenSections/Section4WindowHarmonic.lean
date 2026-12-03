import ChenSections.UpperSupportProof
import ChenSections.Section4WindowRamps

namespace ChenSections.Section4Windows

open Real Finset UpperSupportProof
noncomputable section

def endpointError (c a : ℝ) : ℝ :=
  (c*exp (-a/4)+0.36*exp (-a/2))/a

private theorem endpointError_antitone {c a b : ℝ} (hc : 0≤c) (ha : 0<a) (hab : a≤b) :
    endpointError c b ≤ endpointError c a := by
  unfold endpointError
  apply div_le_div₀ (by positivity) _ ha hab
  exact add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hc)
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num))

private theorem half_open_harmonic (hpsi : IntegratedPsiBound) {a b : ℝ}
    (ha : 23≤exp a) (hab : a≤b) :
    (∑p∈primeInterval (exp a) (exp b), 1/(p:ℝ)) ≤
      log (b/a)+endpointError 0.44 a+endpointError 0.48 b := by
  have h := prime_harmonic_interval hpsi (exp a) (exp b) ha (exp_le_exp.mpr hab)
  rw [harmonicErrorBudget] at h
  simp only [rpow_def_of_pos (exp_pos _),log_exp] at h
  convert h using 1 <;> unfold endpointError <;> ring_nf

/-- Closed endpoints, including an upper endpoint equal to the logarithm of a prime. -/
theorem closed_harmonic (hpsi : IntegratedPsiBound) {a b : ℝ} (ha : 0<a)
    (hcut : 23≤exp a) (hab : a≤b) (s : Finset ℕ)
    (hs : ∀ p∈s, p.Prime ∧ a≤log p ∧ log p≤b) :
    (∑p∈s,1/(p:ℝ)) ≤ log (b/a)+endpointError 0.44 a+endpointError 0.48 b := by
  have hb := ha.trans_le hab
  apply le_of_forall_pos_le_add
  intro ε hε
  have hb' : b < b*exp ε := by nlinarith only [mul_lt_mul_of_pos_left (one_lt_exp_iff.mpr hε) hb]
  have hsum : (∑p∈s,1/(p:ℝ)) ≤ ∑p∈primeInterval (exp a) (exp (b*exp ε)),1/(p:ℝ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hpr,h₁,h₂⟩ := hs p hp
      have h₀ : 0<(p:ℝ) := by exact_mod_cast hpr.pos
      exact mem_primeInterval.mpr ⟨hpr,by simpa only [exp_log h₀] using exp_le_exp.mpr h₁,
        by simpa only [exp_log h₀] using exp_lt_exp.mpr (h₂.trans_lt hb')⟩
    · intros; positivity
  have h := hsum.trans (half_open_harmonic hpsi hcut (hab.trans hb'.le))
  rw [show b*exp ε/a=(b/a)*exp ε by ring,log_mul (div_pos hb ha).ne' (exp_pos _).ne',log_exp] at h
  linarith only [h,endpointError_antitone (by norm_num: (0:ℝ)≤0.48) hb hb'.le]

/-- The diagonal coefficient needed by both sharp and tapered Mellin sums. -/
theorem weighted_harmonic {s : Finset ℕ} (w : ℝ → ℝ) {height mass : ℝ}
    (hw : ∀p∈s, 0≤w (log p) ∧ w (log p)≤height)
    (h : ∑p∈s, 1/(p:ℝ) ≤ mass) :
    ∑p∈s, w (log p)^2/(p:ℝ) ≤ height^2*mass := by
  refine (le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg height)))
  rw [mul_sum]
  apply sum_le_sum; intro p hp
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hw p hp).1 (hw p hp).2 2) (by positivity)

theorem ramp_bin_harmonic {s : Finset ℕ} {cap width a mass : ℝ} (hw : 0<width)
    (hs : ∀ p∈s, a≤log p) (hm : ∑p∈s, 1/(p:ℝ) ≤ mass) :
    ∑p∈s, (shortRamp cap width (log p))^2/(p:ℝ) ≤ shortRamp cap width a ^ 2 * mass :=
  weighted_harmonic _ (fun p hp => ⟨(ramp_bounds _ _ _).1,ramp_antitone hw (hs p hp)⟩) hm

end
end ChenSections.Section4Windows
