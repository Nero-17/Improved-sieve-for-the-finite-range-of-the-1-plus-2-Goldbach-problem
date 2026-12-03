import ChenSections.MiddleQuadraticProfile
import ChenSections.LowerSwitchedProofMellinMoments

namespace ChenSections.SectionFour.QuadraticMellin
open Real Complex MeasureTheory Set ChenMiddle.Conversion SectionFourPrincipal LowerSwitchedProofMellin
noncomputable section

def betaWindow (x : ℝ) : ℂ := (max x 0*max (1-x) 0:ℝ)

def transform (b : ℝ) (s : ℂ) : ℂ :=
  ((43/b:ℝ):ℂ)*LowerSwitchedProofMellin.transform s+((1-43/b:ℝ):ℂ)*kernel 0 s

theorem beta_transform {s : ℂ} (hs : 0<s.re) : HasMellin betaWindow s (kernel 0 s) := by
  let f (j : ℕ) := (Ioc (0:ℝ) 1).indicator (fun x : ℝ => (x:ℂ)^j)
  have hm (j : ℕ) : HasMellin (f j) s (1/(s+j)) := by
    simpa [f,Complex.cpow_natCast] using hasMellin_cpow_Ioc (j:ℂ) (s:=s) (by simp; positivity)
  have hrep : betaWindow=fun x => f 1 x-f 2 x := by
    funext x
    by_cases hx : 0<x
    · by_cases h1 : x≤1
      · simp [betaWindow,f,Set.indicator_of_mem (show x∈Ioc (0:ℝ) 1 from ⟨hx,h1⟩),max_eq_left hx.le,
          max_eq_left (sub_nonneg.mpr h1)]
        ring
      · simp [betaWindow,f,Set.indicator_of_notMem (show x∉Ioc (0:ℝ) 1 from fun hh => h1 hh.2),
          max_eq_right (sub_nonpos.mpr (le_of_not_ge h1))]
    · simp [betaWindow,f,Set.indicator_of_notMem (show x∉Ioc (0:ℝ) 1 from fun hh => hx hh.1),
        max_eq_right (le_of_not_gt hx)]
  rw [hrep]
  have h := hasMellin_sub (hm 1).1 (hm 2).1
  rw [(hm 1).2,(hm 2).2] at h
  refine ⟨h.1,h.2.trans ?_⟩
  have hne (n : ℕ) : s+n≠0 := by
    intro he; have hh := congrArg Complex.re he
    simp at hh; linarith [Nat.cast_nonneg (α:=ℝ) n]
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,kernel]
  field_simp [show s+1 ≠ 0 by simpa using hne 1,show s+2≠0 by simpa using hne 2]
  <;> ring

theorem profile_decomposition {b : ℝ} (hb : 0<b) (x : ℝ) :
    (quadraticProfile b 4 x:ℂ) =
      ((43/b:ℝ):ℂ)*weight x+((1-43/b:ℝ):ℂ)*betaWindow x := by
  by_cases hx : 0≤x
  · by_cases ht : x≤1
    · simp [quadraticProfile,hx,ht,quadraticWeight,Finset.sum_range_succ,weight,betaWindow,
        LowerSwitch.logTruncation,max_eq_left hx,max_eq_left (sub_nonneg.mpr ht)]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hb.ne']
      ring
    · simp [quadraticProfile,ht,weight,betaWindow,max_eq_right (sub_nonpos.mpr (le_of_not_ge ht))]
  · simp [quadraticProfile,hx,weight,betaWindow,max_eq_right (le_of_not_ge hx)]

theorem profile_transform {b : ℝ} (hb : 0<b) {s : ℂ} (hs : 0<s.re) :
    HasMellin (fun x => (quadraticProfile b 4 x:ℂ)) s (transform b s) := by
  have h₁ := weight_hasMellin hs
  have h₂ := beta_transform hs
  have ha := hasMellin_const_smul h₁.1 ((43/b:ℝ):ℂ)
  have hb' := hasMellin_const_smul h₂.1 ((1-43/b:ℝ):ℂ)
  have h := hasMellin_add ha.1 hb'.1
  rw [ha.2,hb'.2,h₁.2,h₂.2] at h
  simp_rw [profile_decomposition hb]
  simpa only [smul_eq_mul,transform] using h

theorem transform_bound {b : ℝ} (hb : 43≤b) (t : ℝ) :
    ‖transform b (critical t)‖ ≤ SharedMoments.mellinAbs t := by
  have hbpos : 0<b := by linarith
  have h : 0≤43/b := by positivity
  have h' : 0≤1-43/b := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hb)
  have hbnd := LowerSwitchedProofMellinBound.transform_le_unshifted t
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h,abs_of_nonneg h']
  have he : ‖kernel 0 (critical t)‖=SharedMoments.mellinAbs t := by norm_num [kernel,critical,SharedMoments.mellinAbs]
  rw [←he]
  linarith only [mul_le_mul_of_nonneg_left hbnd h]

end
end ChenSections.SectionFour.QuadraticMellin
