import ChenSections.SharedWindows
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace ChenSections.Section4Windows

open Finset Real
noncomputable section

/-- Fraction of a prime retained in the short family at the shared cutoff. -/
def shortRamp (cap width x : ℝ) : ℝ := max 0 (min 1 ((cap+width-x)/width))

theorem ramp_bounds (cap width x : ℝ) :
    0 ≤ shortRamp cap width x ∧ shortRamp cap width x ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_one {cap width x : ℝ} (hw : 0<width) (hx : x≤cap) :
    shortRamp cap width x = 1 := by
  have h : 1 ≤ (cap+width-x)/width := (le_div_iff₀ hw).mpr (by linarith)
  simp [shortRamp,min_eq_left h]

theorem ramp_zero {cap width x : ℝ} (hw : 0<width) (hx : cap+width≤x) :
    shortRamp cap width x = 0 := by
  have h : (cap+width-x)/width ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
  exact max_eq_left ((min_le_right _ _).trans h)

theorem ramp_antitone {cap width : ℝ} (hw : 0<width) : Antitone (shortRamp cap width) := by
  intro x y hxy
  exact max_le_max le_rfl (min_le_min le_rfl
    (div_le_div_of_nonneg_right (by linarith) hw.le))

theorem complementary_pair {x y cap width : ℝ} (hw : 0<width) (h : x+y≤2*cap) :
    shortRamp cap width x * shortRamp cap width y +
      (1-shortRamp cap width x)*shortRamp cap width y +
      shortRamp cap width x*(1-shortRamp cap width y) = 1 := by
  have hh : x≤cap ∨ y≤cap := by by_contra! hn; linarith [hn.1,hn.2]
  rcases hh with hx|hy
  · rw [ramp_one hw hx]; ring
  · rw [ramp_one hw hy]; ring

theorem complementary_triple {x y z cap width : ℝ} (hw : 0<width)
    (hxy : x+y≤2*cap) (hxz : x+z≤2*cap) (hyz : y+z≤2*cap) :
    shortRamp cap width x * shortRamp cap width y * shortRamp cap width z +
      (1-shortRamp cap width x)*shortRamp cap width y*shortRamp cap width z +
      shortRamp cap width x*(1-shortRamp cap width y)*shortRamp cap width z +
      shortRamp cap width x*shortRamp cap width y*(1-shortRamp cap width z) = 1 := by
  by_cases hx : x≤cap
  · rw [ramp_one hw hx]
    have h := complementary_pair hw hyz
    linarith only [h]
  · have hy : y≤cap := by linarith
    have hz : z≤cap := by linarith
    rw [ramp_one hw hy,ramp_one hw hz]; ring

theorem complementary_equal_ramp {cap width x : ℝ} (hw : 0<width)
    (hx : cap≤x) (hx' : x≤cap+width) :
    1-shortRamp cap width x = (x-cap)/width := by
  have hn : 0≤(cap+width-x)/width := div_nonneg (by linarith) hw.le
  have hu : (cap+width-x)/width≤1 := (div_le_iff₀ hw).mpr (by linarith)
  rw [shortRamp,min_eq_right hu,max_eq_right hn]
  field_simp <;> ring

/-- A sharp or tapered prime column at an arbitrary Mellin frequency. -/
def primeColumn (s : Finset ℕ) (w : ℝ → ℝ) (v : ℝ) {n : ℕ} (χ : DirichletCharacter ℂ n) : ℂ :=
  ∑ p ∈ s, ((w (log p):ℂ) * (p:ℂ)^(-((1/2:ℂ)+(v:ℂ)*Complex.I))) * χ (p:ZMod n)

theorem column_coefficient {p : ℕ} (hp : p.Prime) (w : ℝ → ℝ) (v : ℝ) :
    ‖(w (log p):ℂ) * (p:ℂ)^(-((1/2:ℂ)+(v:ℂ)*Complex.I))‖^2 =
      (w (log p))^2/(p:ℝ) := by
  have h₀ : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have he : ‖(p:ℂ)^(-((1/2:ℂ)+(v:ℂ)*Complex.I))‖ = (sqrt p)⁻¹ := by
    rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos h₀,Complex.neg_re]
    have hre : ((1/2:ℂ)+(v:ℂ)*Complex.I).re = 1/2 := by simp
    rw [hre,Real.rpow_neg h₀.le,Real.sqrt_eq_rpow]
  rw [norm_mul,he,mul_pow,inv_pow,sq_sqrt h₀.le,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_eq_mul_inv]

theorem mixed_prime_window {v u : ℕ} [NeZero v] (hu : Squarefree u)
    (hv : Odd v) (ho : Odd u) (hc : v.Coprime u) (s : Finset ℕ) (w : ℝ → ℝ) (τ : ℝ)
    {a b H : ℝ} (hab : a≤b) (hs : ∀ p∈s, p.Prime ∧ Odd p ∧ a≤log p ∧ log p≤b)
    (hm : ∑p∈s, (w (log p))^2/(p:ℝ) ≤ H) :
    (∑ χ ∈ SharedWindows.mixedFamily v u, ‖primeColumn s w τ χ‖^2)/((v*u).totient:ℝ) ≤
    H*SharedWindows.density u + (H*(exp b-exp a)/2)*SharedWindows.correction u/v := by
  apply SharedWindows.mixed_meanSquare hu hv ho hc _ (exp_le_exp.mpr hab)
  · intro p hp
    obtain ⟨hpr,hod,ha,hb⟩ := hs p hp
    have h₀ : 0<(p:ℝ) := by exact_mod_cast hpr.pos
    exact ⟨hod,by simpa only [exp_log h₀] using exp_le_exp.mpr ha,
      by simpa only [exp_log h₀] using exp_le_exp.mpr hb⟩
  · exact (sum_congr rfl (fun p hp => column_coefficient (hs p hp).1 w τ)).le.trans hm

theorem pure_prime_window {u : ℕ} (hu : Squarefree u) (ho : Odd u)
    (s : Finset ℕ) (w : ℝ → ℝ) (τ : ℝ) {a b H : ℝ} (hab : a≤b)
    (hs : ∀ p∈s, p.Prime ∧ Odd p ∧ a≤log p ∧ log p≤b)
    (hm : ∑p∈s, (w (log p))^2/(p:ℝ) ≤ H) :
    (∑ χ ∈ PrimitiveCharacters.primitiveFamily u, ‖primeColumn s w τ χ‖^2)/(u.totient:ℝ) ≤
    H*SharedWindows.density u + (H*(exp b-exp a)/2)*SharedWindows.correction u := by
  apply SharedWindows.primitive_meanSquare hu ho _ (exp_le_exp.mpr hab)
  · intro p hp
    obtain ⟨hpr,hod,ha,hb⟩ := hs p hp
    have h₀ : 0<(p:ℝ) := by exact_mod_cast hpr.pos
    exact ⟨hod,by simpa only [exp_log h₀] using exp_le_exp.mpr ha,
      by simpa only [exp_log h₀] using exp_le_exp.mpr hb⟩
  · exact (sum_congr rfl (fun p hp => column_coefficient (hs p hp).1 w τ)).le.trans hm

end
end ChenSections.Section4Windows
