import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Partial summation for positive atomic masses at real locations, including
strict sieve endpoints. The bound needs only upper tails and monotonicity.
No differentiability of the linear-sieve functions is required. -/
namespace ChenSections.UpperBranchHarmonic
open Finset intervalIntegral Set MeasureTheory

private theorem integral_on_subinterval {f : ℝ → ℝ} {a b l r : ℝ}
    (hf : ContinuousOn f (Icc a b)) (ha : a ≤ l) (hl : l ≤ r) (hb : r ≤ b) :
    IntervalIntegrable f volume l r := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hl]
  exact hf.mono (Icc_subset_Icc ha hb)

/-- Positive atomic measures with upper-tail error δ can be integrated
against any nonnegative, nondecreasing continuous weight. The total error
is δ times the final value of the weight. -/
theorem monotone_atomic_sum (S : Finset ℕ) (position mass : ℕ → ℝ)
    (w density : ℝ → ℝ) {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ)
    (hloc : ∀ p ∈ S, position p ∈ Icc a b)
    (hm : ∀ p ∈ S, 0 ≤ mass p)
    (hW : ContinuousOn w (Icc a b)) (hinc : MonotoneOn w (Icc a b)) (h₀ : 0 ≤ w a)
    (hd : ContinuousOn density (Icc a b)) (hd₀ : ∀ x ∈ Icc a b, 0 ≤ density x)
    (htail : ∀ x ∈ Icc a b, ∑ p ∈ S.filter (fun p => x ≤ position p), mass p ≤
      (∫ t in x..b, density t) + δ) :
    (∑ p ∈ S, w (position p)*mass p) ≤ (∫ x in a..b, w x*density x) + δ*w b := by
  classical
  have hind (T : Finset ℕ) : T ⊆ S → ∀ l ∈ Icc a b, ∀ base ≤ w l,
      (∀ p ∈ T, l ≤ position p) →
      (∑ p ∈ T, (w (position p)-base)*mass p) ≤
      (∫ x in l..b, (w x-base)*density x) + δ*(w b-base) := by
    refine Finset.strongInductionOn T ?_
    · intro T ih hTS l hl base hb hT
      have hnon {s t : ℝ} (hs : l ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
          0 ≤ ∫ x in s..t, (w x-base)*density x := by
        apply intervalIntegral.integral_nonneg hst
        intro x hx
        have hxl := hs.trans hx.1
        have hxab : x ∈ Icc a b := ⟨hl.1.trans hxl,hx.2.trans ht⟩
        exact mul_nonneg (sub_nonneg.mpr (hb.trans (hinc hl hxab hxl))) (hd₀ x hxab)
      by_cases hne : T.Nonempty
      · let t := (T.image position).min' (hne.image position)
        have htmem : t ∈ T.image position := min'_mem _ _
        obtain ⟨p,hp,hpt⟩ := mem_image.mp htmem
        have hmin (q : ℕ) (hq : q ∈ T) : t ≤ position q :=
          min'_le _ _ (mem_image_of_mem position hq)
        have ht : t ∈ Icc a b := hpt ▸ hloc p (hTS hp)
        have hlt : l ≤ t := hpt ▸ hT p hp
        have hpos : 0 ≤ w t-base := sub_nonneg.mpr (hb.trans (hinc hl ht hlt))
        have hi := ih (T.erase p) (erase_ssubset hp) (fun _ h => hTS (mem_of_mem_erase h))
          t ht (w t) le_rfl (fun q hq => hmin q (mem_of_mem_erase hq))
        have hmass : ∑ q ∈ T, mass q ≤ (∫ x in t..b, density x) + δ := by
          apply le_trans _ (htail t ht)
          apply sum_le_sum_of_subset_of_nonneg
          · exact fun q hq => mem_filter.mpr ⟨hTS hq,hmin q hq⟩
          · exact fun q hq _ => hm q (mem_filter.mp hq).1
        have heq :
            ∑ q ∈ T, (w (position q)-base)*mass q =
              (w t-base)*(∑ q ∈ T, mass q) +
              ∑ q ∈ T.erase p, (w (position q)-w t)*mass q := by
          have hz : ∑ q ∈ T.erase p, (w (position q)-w t)*mass q =
                    ∑ q ∈ T, (w (position q)-w t)*mass q := by
            simpa [hpt] using sum_erase_add (s := T) (fun q => (w (position q)-w t)*mass q) hp
          rw [hz,mul_sum,←sum_add_distrib]
          exact sum_congr rfl fun q _ => by ring
        have hc := integral_on_subinterval hd ht.1 ht.2 le_rfl
        have hi₁ (c : ℝ) {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
            IntervalIntegrable (fun x => (w x-c)*density x) volume u v :=
          integral_on_subinterval ((hW.sub (continuousOn_const (c := c))).mul hd) hu huv hv
        have heqi : (w t-base)*(∫ x in t..b, density x) +
            (∫ x in t..b, (w x-w t)*density x) = ∫ x in t..b, (w x-base)*density x := by
          rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add
            (f := fun x => (w t-base)*density x) (g := fun x => (w x-w t)*density x)
            (hc.const_mul _) (hi₁ _ ht.1 ht.2 le_rfl)]
          apply intervalIntegral.integral_congr
          intro x hx
          dsimp only
          ring
        have hadd := integral_add_adjacent_intervals (hi₁ base hl.1 hlt ht.2)
          (hi₁ base ht.1 ht.2 le_rfl)
        rw [heq]
        nlinarith only [hi, mul_le_mul_of_nonneg_left hmass hpos, heqi, hadd,
          hnon le_rfl hlt ht.2]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]
        exact add_nonneg (hnon le_rfl hl.2 le_rfl)
          (mul_nonneg hδ (sub_nonneg.mpr (hb.trans (hinc hl ⟨hab,le_rfl⟩ hl.2))))
  simpa using hind S (by intro p hp; exact hp) a ⟨le_rfl,hab⟩ 0 h₀
    (fun p hp => (hloc p hp).1)


/-- The prefix version for a decreasing weight; equality at atoms is
retained in the prefix bound. -/
theorem antitone_atomic_sum (S : Finset ℕ) (position mass : ℕ → ℝ)
    (w density : ℝ → ℝ) {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ)
    (hloc : ∀ p ∈ S, position p ∈ Icc a b) (hm : ∀ p ∈ S, 0 ≤ mass p)
    (hW : ContinuousOn w (Icc a b)) (hdec : AntitoneOn w (Icc a b)) (h₀ : 0 ≤ w b)
    (hd : ContinuousOn density (Icc a b)) (hd₀ : ∀ x ∈ Icc a b, 0 ≤ density x)
    (hprefix : ∀ x ∈ Icc a b, ∑ p ∈ S.filter (fun p => position p ≤ x), mass p ≤
      (∫ t in a..x, density t) + δ) :
    (∑ p ∈ S, w (position p)*mass p) ≤ (∫ x in a..b, w x*density x) + δ*w a := by
  have flip {x:ℝ} (hx : x ∈ Icc (-b) (-a)) : -x ∈ Icc a b :=
    ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have h := monotone_atomic_sum S (fun p => -position p) mass
    (fun x => w (-x)) (fun x => density (-x)) (neg_le_neg hab) hδ
    (fun p hp => ⟨neg_le_neg (hloc p hp).2,neg_le_neg (hloc p hp).1⟩) hm
    (hW.comp continuous_neg.continuousOn (fun _ hx => flip hx))
    (fun _ hx _ hy hxy => hdec (flip hy) (flip hx) (neg_le_neg hxy))
    (by simpa using h₀) (hd.comp continuous_neg.continuousOn (fun _ hx => flip hx))
    (fun x hx => hd₀ _ (flip hx))
  have ht (x : ℝ) (hx : x ∈ Icc (-b) (-a)) :
      (∑ p ∈ S.filter (fun p => x ≤ -position p), mass p) ≤
        (∫ t in x..(-a), density (-t)) + δ := by
    rw [intervalIntegral.integral_comp_neg]
    have heq : S.filter (fun p => x ≤ -position p) = S.filter (fun p => position p ≤ -x) := by
      ext p
      simp only [mem_filter]
      constructor <;> rintro ⟨hp,h⟩ <;> exact ⟨hp,by linarith⟩
    simpa only [heq,neg_neg] using hprefix (-x) (flip hx)
  specialize h ht
  have he := intervalIntegral.integral_comp_neg (fun t:ℝ => w t*density t) (a := -b) (b := -a)
  simpa [he] using h

end ChenSections.UpperBranchHarmonic

