import ChenSections.SharedWindowsSpacing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

namespace ChenSections.Section4Windows

open Finset Real Set MeasureTheory intervalIntegral
noncomputable section

/-- The integral inequality for a single residue class, with arbitrary
decreasing weight. The summation points lie at least one gap above the
starting point, including the first point. -/
theorem separated_companions (s : Finset ℕ) (F : ℝ → ℝ) {start gap : ℝ}
    (hgap : 0 ≤ gap) {top : ℝ} (hst : start≤top)
    (hF : ContinuousOn F (Icc start top)) (hmono : AntitoneOn F (Icc start top))
    (hnonneg : ∀ t ∈ Icc start top, 0≤F t)
    (hs : ∀ n∈s, start+gap ≤ n ∧ (n:ℝ) ≤ top)
    (hsep : ∀ x∈s, ∀ y∈s, x<y → gap ≤ (y:ℝ)-x) :
    gap*(∑ n∈s, F n) ≤ ∫ t in start..top, F t := by
  induction s using Finset.induction_on_max generalizing top with
  | empty =>
    simp only [sum_empty,mul_zero]
    exact integral_nonneg hst hnonneg
  | insert n s hn ih =>
    have hn0 := hs n (mem_insert_self _ _)
    have hleft : start≤(n:ℝ)-gap := by linarith [hn0.1]
    have hright : (n:ℝ)-gap≤n := by linarith
    have hsub {a b : ℝ} (ha : start≤a) (hb : b≤top) : Icc a b ⊆ Icc start top :=
      fun _ ht => ⟨ha.trans ht.1,ht.2.trans hb⟩
    have h1 := ih hleft (hF.mono (hsub le_rfl (hright.trans hn0.2)))
      (hmono.mono (hsub le_rfl (hright.trans hn0.2))) (fun t ht => hnonneg t (hsub le_rfl (hright.trans hn0.2) ht))
      (fun x hx => ⟨(hs x (mem_insert_of_mem hx)).1,by
        linarith [hsep x (mem_insert_of_mem hx) n (mem_insert_self _ _) (hn x hx)]⟩)
      (fun x hx y hy => hsep x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
    have hi {a b : ℝ} (ha : start≤a) (hb : b≤top) (hab : a≤b) :
        IntervalIntegrable F volume a b := (hF.mono (hsub ha hb)).intervalIntegrable_of_Icc hab
    have rect := integral_mono_on hright (intervalIntegrable_const (c:=F n)) (hi hleft hn0.2 hright)
      (fun t ht => hmono (hsub hleft hn0.2 ht)
        ⟨hleft.trans hright,hn0.2⟩ ht.2)
    rw [intervalIntegral.integral_const,smul_eq_mul] at rect
    have ht := integral_nonneg (μ:=volume) hn0.2 (fun t ht => hnonneg t (hsub (hleft.trans hright) le_rfl ht))
    rw [←integral_add_adjacent_intervals (hi le_rfl hn0.2 (hleft.trans hright))
      (hi (hleft.trans hright) le_rfl hn0.2),
      ←integral_add_adjacent_intervals (hi le_rfl (hright.trans hn0.2) hleft) (hi hleft hn0.2 hright)]
    rw [sum_insert (fun h => (lt_irrefl n) (hn n h)),mul_add]
    linarith only [h1,rect,ht]

private theorem two_modulus_gap {a b m : ℕ} (hm : Odd m) (ha : Odd a) (hb : Odd b)
    (hab : a < b) (hd : (m:ℤ) ∣ (b:ℤ)-a) : (2:ℝ)*m ≤ (b:ℝ)-a := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  obtain ⟨w,hw⟩ := hm
  obtain ⟨k,hk⟩ := hd
  have hm0 : 0<(m:ℤ) := by exact_mod_cast (by omega : 0<m)
  have hk0 : 0<k := (mul_pos_iff_of_pos_left hm0).mp (by rw [←hk]; exact sub_pos.mpr (by exact_mod_cast hab))
  have he := congrArg (fun x : ℤ => x%2) hk
  change ((b:ℤ)-a)%2 = ((m:ℤ)*k)%2 at he
  rw [Int.sub_emod,Int.mul_emod,show (m:ℤ)%2=1 by omega,
    show (a:ℤ)%2=1 by omega,show (b:ℤ)%2=1 by omega] at he
  have h := mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ k by omega) hm0.le
  rw [←hk] at h
  exact_mod_cast (show (2:ℤ)*m≤b-a by linarith)

theorem residue_companions (s : Finset ℕ) (p m : ℕ) (F : ℝ → ℝ) {top : ℝ}
    (hm : Odd m) (hp : p∈s) (hs : ∀ n∈s, Odd n ∧ (n:ℝ)≤top)
    (hF : ContinuousOn F (Icc (p:ℝ) top)) (hmono : AntitoneOn F (Icc (p:ℝ) top))
    (hpos : ∀ t∈Icc (p:ℝ) top, 0≤F t) :
    (2*(m:ℝ))*(∑ n∈s.filter (fun n => p<n ∧ (m:ℤ)∣(n:ℤ)-p), F n) ≤ ∫t in (p:ℝ)..top,F t := by
  refine separated_companions _ F (by positivity) (hs p hp).2 hF hmono hpos ?_ ?_
  · intro n hn
    obtain ⟨hn',hp',hmod⟩ := mem_filter.mp hn
    exact ⟨by linarith [two_modulus_gap hm (hs p hp).1 (hs n hn').1 hp' hmod],(hs n hn').2⟩
  · intro x hx y hy hxy
    obtain ⟨hx',_,hxmod⟩ := mem_filter.mp hx
    obtain ⟨hy',_,hymod⟩ := mem_filter.mp hy
    apply two_modulus_gap hm (hs x hx').1 (hs y hy').1 hxy
    convert dvd_sub hymod hxmod using 1
    ring

/-- The companion integral with both orders accounted for. It can be used at
every odd divisor in the primitive-character expansion. -/
theorem ordered_companion_bound (s : Finset ℕ) (m : ℕ) (F : ℝ → ℝ) {bottom top : ℝ}
    (hm : Odd m) (hs : ∀ p∈s, Odd p ∧ (p:ℝ)∈Icc bottom top)
    (hc : ContinuousOn F (Icc bottom top)) (ha : AntitoneOn F (Icc bottom top))
    (hF : ∀t∈Icc bottom top,0≤F t) :
    (m:ℝ)*(∑p∈s, ∑q∈s, if SharedWindows.onCongruence m p q then F p*F q else 0) ≤
      ∑p∈s, F p * ∫t in (p:ℝ)..top, F t := by
  classical
  let term (p q : ℕ) := if p<q ∧ (m:ℤ)∣(q:ℤ)-p then F p*F q else 0
  have he (p q : ℕ) : (if SharedWindows.onCongruence m p q then F p*F q else 0) =
      term p q+term q p := by
    by_cases h : (m:ℤ)∣(q:ℤ)-p
    · have h' : (m:ℤ)∣(p:ℤ)-q := by rwa [←dvd_neg,neg_sub]
      rcases lt_trichotomy p q with hp|hp|hp
      · simp [term,SharedWindows.onCongruence,h,h',hp,hp.not_gt,hp.ne]
      · subst q; simp [term,SharedWindows.onCongruence]
      · simp [term,SharedWindows.onCongruence,h,h',hp,hp.not_gt,hp.ne',mul_comm]
    · have h' : ¬(m:ℤ)∣(p:ℤ)-q := by rwa [←dvd_neg,neg_sub]
      simp [term,SharedWindows.onCongruence,h,h']
  simp_rw [he,Finset.sum_add_distrib]
  rw [show (∑p∈s,∑q∈s,term q p) = ∑p∈s,∑q∈s,term p q from Finset.sum_comm]
  rw [←two_mul,←mul_assoc,mul_comm (m:ℝ) 2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hsub : Icc (p:ℝ) top ⊆ Icc bottom top := fun _ ht => ⟨(hs p hp).2.1.trans ht.1,ht.2⟩
  have hh := residue_companions s p m F hm hp (fun q hq => ⟨(hs q hq).1,(hs q hq).2.2⟩)
    (hc.mono hsub) (ha.mono hsub) (fun t ht => hF t (hsub ht))
  have h := mul_le_mul_of_nonneg_left hh (hF p (hs p hp).2)
  have row : (∑q∈s,term p q) = F p * ∑q∈s.filter (fun q => p<q ∧ (m:ℤ)∣(q:ℤ)-p), F q := by
    rw [Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _
    by_cases hv : p<q ∧ (m:ℤ)∣(q:ℤ)-p <;> simp [term,hv]
  rw [row]; linarith only [h]

end
end ChenSections.Section4Windows
