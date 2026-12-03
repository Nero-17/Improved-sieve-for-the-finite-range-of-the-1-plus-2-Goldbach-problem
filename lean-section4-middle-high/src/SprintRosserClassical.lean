import ChenSections.UpperMassProofRecurrence
import ChenSections.UpperMassProofCalibration

/-! The comparison proof is adapted from the verified Sections 2–3 source, UpperMassProofComparison.lean. The sole new exported result below bounds the unrestricted even geometric rejection sum.
-/

namespace UnifiedSievePilot.SprintRosserClassical

noncomputable section

open MeasureTheory Set ChenSections.UpperMass ChenSections.UpperMassProof Chen.LinearSieve
open scoped ENNReal
open scoped Topology

private def validThreshold (n : ℕ) (s : ℝ) := 1 ≤ s ∧ (n%2=1 → 2 ≤ s)

private theorem levelFacts {n : ℕ} {s w : ℝ} (hs : validThreshold (n+1) s)
    (hw : w ∈ levelRange n s) :
    validThreshold n (w-1) ∧ rosserContinuousCutoff (n+2) ≤ w := by
  have h₁ := hw.1
  have h₂ := hw.2
  by_cases hpar : n%2=0
  · have hodd : (n+1)%2=1 := by omega
    have he : Even (n+2) := Nat.even_iff.mpr (by omega)
    have hs₂ := hs.2 hodd
    exact ⟨⟨by linarith, by omega⟩, by simp [rosserContinuousCutoff, he]; linarith⟩
  · have h₃ := h₂ (by omega)
    have he : ¬ Even (n+2) := by rw [Nat.even_iff]; omega
    exact ⟨⟨by linarith, by intro; linarith⟩, by simpa [rosserContinuousCutoff, he] using h₃.le⟩

private theorem compactLIntegral {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hf : ∀ t ∈ Icc a b, 0 ≤ f t) :
    (∫⁻ t in Icc a b, ENNReal.ofReal (f t)) = ENNReal.ofReal (∫ t in a..b, f t) := by
  have hsets : Icc a b =ᵐ[(volume : Measure ℝ)] Ioc a b := Ioc_ae_eq_Icc.symm
  rw [setLIntegral_congr hsets, intervalIntegral.integral_of_le hab]
  exact (ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => hf t ⟨ht.1.le, ht.2⟩))).symm

private theorem singletonIntegral_upper {s : ℝ} (hs : 0 < s) :
    geometricTerm 0 s ≤ ENNReal.ofReal (max (3/s-1) 0) := by
  let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have hmap := (volume_preserving_funUnique (Fin 1) ℝ).symm.lintegral_comp
    (measurable_geometricIntegrand 0 s)
  have he (t : ℝ) : e t = fun _ : Fin 1 => t := rfl
  have hu : min (s/3) 1 ≤ 1 := min_le_right _ _
  have hl : 0 < min (s/3) 1 := lt_min (by linarith) zero_lt_one
  have hc : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Icc (min (s/3) 1) 1) :=
    (continuousOn_id.pow 2).inv₀ fun t ht => pow_ne_zero _ (hl.trans_le ht.1).ne'
  calc
    _ = ∫⁻ t : ℝ, geometricIntegrand 0 s (e t) := hmap.symm
    _ ≤ ∫⁻ t in Icc (min (s/3) 1) 1, ENNReal.ofReal ((t^2)⁻¹) := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_mono
      intro t
      change geometricIntegrand 0 s (e t) ≤ _
      rw [he]
      by_cases h : (fun _ : Fin 1 => t) ∈ firstRejection 0 s ∩ orderedSimplex 0
      · have hthree : prefixTest (fun _ : Fin 1 => t) (Fin.last 0) = 3*t := by
          simp [prefixTest]; ring
        have h₁ := (firstRejection_iff.mp h.1).1
        rw [hthree] at h₁
        have hmem : t ∈ Icc (min (s/3) 1) 1 :=
          ⟨(min_le_left _ _).trans (by linarith), h.2.2.2 0⟩
        rw [geometricIntegrand, indicator_of_mem h, indicator_of_mem hmem]
        simp [prefixKernel]
      · rw [geometricIntegrand, indicator_of_notMem h]; exact zero_le
    _ = ENNReal.ofReal (max (3/s-1) 0) := by
      rw [compactLIntegral hu hc (fun t _ => inv_nonneg.mpr (sq_nonneg t)), singletonRejectionIntegral hs]

/-- The first geometric term equals the explicit singleton mass. -/
theorem geometricTerm_zero {s : ℝ} (hs : 0 < s) :
    geometricTerm 0 s = ENNReal.ofReal (max (3/s-1) 0) := by
  apply le_antisymm (singletonIntegral_upper hs)
  by_cases h : s ≤ 3
  · let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
    have hmap := (volume_preserving_funUnique (Fin 1) ℝ).symm.lintegral_comp
      (measurable_geometricIntegrand 0 s)
    have he (t : ℝ) : e t = fun _ : Fin 1 => t := rfl
    have hu : s/3 ≤ 1 := by linarith
    have hl : 0 < s/3 := by linarith
    have hc : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Icc (s/3) 1) :=
      (continuousOn_id.pow 2).inv₀ fun t ht => pow_ne_zero _ (hl.trans_le ht.1).ne'
    have hv := singletonRejectionIntegral hs
    rw [min_eq_left hu] at hv
    rw [← hv, ← compactLIntegral hu hc (fun t _ => inv_nonneg.mpr (sq_nonneg t))]
    change _ ≤ ∫⁻ x, geometricIntegrand 0 s x
    refine le_trans ?_ hmap.le
    rw [← lintegral_indicator measurableSet_Icc]
    apply lintegral_mono
    intro t
    change _ ≤ geometricIntegrand 0 s (e t)
    rw [he]
    by_cases ht : t ∈ Icc (s/3) 1
    · have hthree : prefixTest (fun _ : Fin 1 => t) (Fin.last 0) = 3*t := by
        simp [prefixTest]; ring
      have hmem : (fun _ : Fin 1 => t) ∈ firstRejection 0 s ∩ orderedSimplex 0 := by
        refine ⟨firstRejection_iff.mpr ⟨hthree ▸ (by linarith [ht.1]),?_⟩,
          (fun _ _ _ => le_rfl),fun _ => hl.trans_le ht.1,fun _ => ht.2⟩
        intro j hj
        have hj0 := j.isLt
        change j.val < 0 at hj
        omega
      rw [indicator_of_mem ht,geometricIntegrand,indicator_of_mem hmem]
      simp [prefixKernel]
    · rw [indicator_of_notMem ht]
      exact zero_le
  · rw [max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hs).mpr (by linarith))), ENNReal.ofReal_zero]
    exact zero_le

private theorem singletonIntegral_le {s : ℝ} (hs : 0 < s) :
    geometricTerm 0 s ≤ ENNReal.ofReal (rosserContinuousTerm 1 s) := by
  rw [geometricTerm_zero hs]
  apply le_of_eq
  rw [rosserContinuousTerm_one s hs]
  congr 1
  by_cases h : s ≤ 3
  · rw [max_eq_left (sub_nonneg.mpr ((le_div_iff₀ hs).mpr (by linarith))),
      max_eq_left (sub_nonneg.mpr h)]
    field_simp
  · rw [max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hs).mpr (by linarith))),
      max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), zero_div]

private theorem termComparison (n : ℕ) (s : ℝ) (hs : validThreshold n s) :
    geometricTerm n s ≤ ENNReal.ofReal (rosserContinuousTerm (n+1) s) := by
  induction n generalizing s with
  | zero => exact singletonIntegral_le (by linarith [hs.1])
  | succ n ih =>
    let c := rosserContinuousCutoff (n+2)
    let B : ℝ := n+4
    let a := tailCutoff c B s
    let f := fun w => rosserContinuousTerm (n+1) (w-1)
    have hc := rosserContinuousCutoff_bounds (n+2)
    have hcB : c ≤ B := by dsimp [c,B]; linarith [hc.2, Nat.cast_nonneg (α := ℝ) n]
    have hal : c ≤ a := (tailCutoff_mem c B s hcB).1
    have hab : a ≤ B := (tailCutoff_mem c B s hcB).2
    have hwpos (w : ℝ) (hw : w ∈ Icc a B) : 0 < w-1 := by dsimp [c] at hal; linarith [hc.1,hw.1]
    have hcont : ContinuousOn f (Icc a B) :=
      (continuousOn_rosserContinuousTerm (n+1)).comp (continuousOn_id.sub continuousOn_const) hwpos
    have hnonneg (w : ℝ) (hw : w ∈ Icc a B) : 0 ≤ f w := rosserContinuousTerm_nonneg _ _ (hwpos _ hw)
    have hlate (w : ℝ) (hw : B ≤ w) : f w = 0 := by
      apply rosserContinuousTerm_eq_zero
      dsimp [B] at hw
      push_cast
      linarith
    have hcut : ∫⁻ w in levelRange n s, ENNReal.ofReal (f w) ≤
        ∫⁻ w in Icc a B, ENNReal.ofReal (f w) := by
      have he (w : ℝ) : ENNReal.ofReal (f w) =
          (Iic B).indicator (fun x => ENNReal.ofReal (f x)) w := by
        by_cases h : w ≤ B
        · exact (indicator_of_mem (show w ∈ Iic B from h) (fun x => ENNReal.ofReal (f x))).symm
        · simp [indicator_of_notMem (show w ∉ Iic B from h), hlate w (le_of_not_ge h)]
      calc
        _ = ∫⁻ w in levelRange n s, (Iic B).indicator (fun x => ENNReal.ofReal (f x)) w :=
          lintegral_congr he
        _ = ∫⁻ w in Iic B ∩ levelRange n s, ENNReal.ofReal (f w) := by
          rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
        _ ≤ _ := by
          apply lintegral_mono_set
          intro w hw
          have ha : a ≤ w := (min_le_left _ _).trans (max_le hw.2.1 (levelFacts hs hw.2).2)
          exact ⟨ha,hw.1⟩
    have hm : MeasurableSet (levelRange n s) := by
      by_cases h : (n+1)%2=0
      · have he : levelRange n s = Ici s ∩ Ioi 3 := by ext x; simp [levelRange, h]
        rw [he]; exact measurableSet_Ici.inter measurableSet_Ioi
      · have he : levelRange n s = Ici s := by ext x; simp [levelRange, h]
        rw [he]; exact measurableSet_Ici
    have hDom : ENNReal.ofReal s * geometricTerm (n+1) s ≤
        ENNReal.ofReal (∫ t in a..B, f t) := by
      rw [geometricRecurrence n s (by linarith [hs.1])]
      exact ((setLIntegral_mono' hm fun w hw => ih _ (levelFacts hs hw).1).trans hcut).trans_eq
        (compactLIntegral hab hcont hnonneg)
    have hspos : 0 < s := by linarith [hs.1]
    calc
      _ = ENNReal.ofReal s⁻¹ * (ENNReal.ofReal s * geometricTerm (n+1) s) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hspos.le), inv_mul_cancel₀ hspos.ne']
        simp
      _ ≤ ENNReal.ofReal s⁻¹ * ENNReal.ofReal (∫ t in a..B, f t) :=
        mul_le_mul_of_nonneg_left hDom zero_le
      _ = _ := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hspos.le)]
        change ENNReal.ofReal (s⁻¹ * _) = ENNReal.ofReal ((∫ t in a..B, f t)/s)
        congr 1
        ring

private theorem ofReal_sum {ι : Type*} (indices : Finset ι) (f : ι → ℝ)
    (nonnegative : ∀ index, 0 ≤ f index) :
    ENNReal.ofReal (∑ index ∈ indices, f index) =
      ∑ index ∈ indices, ENNReal.ofReal (f index) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp
  | insert index indices outside ih =>
    rw [Finset.sum_insert outside, Finset.sum_insert outside,
      ENNReal.ofReal_add (nonnegative _) (Finset.sum_nonneg fun i _ => nonnegative i), ih]

/-- Every truncated sum of unrestricted even rejection integrals is at most
one when the capacity, in units of the largest label, is at least two. -/
theorem even_geometric_finite_le_one {capacity : ℝ} (lower : 2 ≤ capacity) (depth : ℕ) :
    (∑ k ∈ Finset.range depth, geometricTerm (2 * k + 1) capacity) ≤ 1 := by
  have nonnegative (k : ℕ) : 0 ≤ rosserContinuousTerm (2 * k + 2) capacity :=
    rosserContinuousTerm_nonneg _ _ (by linarith)
  have lowerError : lowerContinuousError capacity ≤ 1 := by
    have functionNonnegative := (lowerFunction_bounds lower).1
    rw [lowerFunction_eq_Rosser lower] at functionNonnegative
    exact sub_nonneg.mp functionNonnegative
  calc
    _ ≤ ∑ k ∈ Finset.range depth, ENNReal.ofReal (rosserContinuousTerm (2 * k + 2) capacity) :=
      Finset.sum_le_sum fun k _ =>
        termComparison (2 * k + 1) capacity ⟨by linarith, fun _ => lower⟩
    _ = ENNReal.ofReal (∑ k ∈ Finset.range depth, rosserContinuousTerm (2 * k + 2) capacity) :=
      (ofReal_sum _ _ nonnegative).symm
    _ ≤ ENNReal.ofReal (lowerContinuousError capacity) := ENNReal.ofReal_le_ofReal
      ((summable_even_rosserContinuousTerm capacity lower).sum_le_tsum _ (fun k _ => nonnegative k))
    _ ≤ 1 := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal lowerError

#print axioms even_geometric_finite_le_one

end

end UnifiedSievePilot.SprintRosserClassical
