import ChenSections.UpperMassProofExpected

/-! Real expectations of the two recursively constructed Rosser masses. -/

namespace ChenSections.UpperMassProof

noncomputable section

open MeasureTheory Set
open scoped ENNReal

theorem allLabelLaw_probability (d : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) : IsProbabilityMeasure (allLabelLaw d g) := by
  let (i : Fin d) : IsProbabilityMeasure (UpperLabels.labelMeasure g i.val) :=
    ⟨UpperLabels.labelMeasure_univ g hg hg' i.val⟩
  unfold allLabelLaw
  infer_instance

theorem allLabelLaw_windows (d : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) :
    ∀ᵐ x ∂allLabelLaw d g, ∀ i : Fin d, x i ∈ UpperLabels.window g i := by
  let := allLabelLaw_probability d g hg hg'
  let (i : Fin d) : IsProbabilityMeasure (UpperLabels.labelMeasure g i.val) :=
    ⟨UpperLabels.labelMeasure_univ g hg hg' i.val⟩
  let B := fun i : Fin d => UpperLabels.window g i.val
  have hmem : univ.pi B ∈ ae (allLabelLaw d g) := by
    apply (mem_ae_iff_prob_eq_one (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc))).mpr
    rw [allLabelLaw,Measure.pi_pi]
    apply Finset.prod_eq_one
    intro i _
    rw [← UpperLabels.labelMeasure_univ g hg hg' i.val]
    unfold UpperLabels.labelMeasure
    rw [withDensity_apply _ measurableSet_Ioc, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_restrict measurableSet_Ioc, Measure.restrict_univ]
    simp [UpperLabels.window]
  filter_upwards [hmem] with x hx i
  exact hx i (mem_univ i)

/-- Every finite signed mass is integrable for a finite label measure and
measurable pruning tests. -/
theorem integrable_rosserMass {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (g : α → ℝ) (passes : Ω → List α → α → Bool)
    (hm : ∀ w p, MeasurableSet {x | passes x w p = true}) (ps w : List α) :
    Integrable (fun x => (UpperMass.rosserMass g (passes x) ps w).1) μ ∧
    Integrable (fun x => (UpperMass.rosserMass g (passes x) ps w).2) μ := by
  induction ps generalizing w with
  | nil => exact ⟨integrable_const 1,integrable_const 1⟩
  | cons p ps ih =>
    obtain ⟨hsu,hsl⟩ := ih w
    obtain ⟨htu,htl⟩ := ih (p::w)
    refine ⟨hsu.sub ?_,hsl.sub (htu.const_mul (g p))⟩
    apply ((htl.const_mul (g p)).indicator (hm w p)).congr
    exact ae_of_all _ (fun x => by by_cases h : passes x w p = true <;> simp [h])

private theorem realCharge_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (hf : Integrable f μ) (H : Ω → ℝ≥0∞)
    (hpoint : ∀ᵐ x ∂μ, ENNReal.ofReal (f x) ≤ H x) (c : ℝ) (hc : 0 ≤ c)
    (hH : (∫⁻ x, H x ∂μ) ≤ ENNReal.ofReal c) : (∫ x, f x ∂μ) ≤ c := by
  let pos := fun x => max (f x) 0
  have hp : Integrable pos μ := hf.pos_part
  have hn (x) : 0 ≤ pos x := le_max_right _ _
  apply (integral_mono hf hp (fun _ => le_max_left _ _)).trans
  have hE : ENNReal.ofReal (∫ x, pos x ∂μ) ≤ ENNReal.ofReal c := by
    rw [ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ hn)]
    apply le_trans (lintegral_mono_ae ?_) hH
    filter_upwards [hpoint] with x hx
    rcases le_total 0 (f x) with h | h
    · simpa [pos,max_eq_left h] using hx
    · simp [pos,max_eq_right h]
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hn), ENNReal.toReal_ofReal hc] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hE

theorem upperRealMass_le {α : Type*} (d K : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (s : ℝ) (hs : 1 ≤ s) (density : α → ℝ) (ps : List α)
    (hprod : 0 < UpperMass.sieveProduct density ps)
    (passes : (Fin d → ℝ) → List α → α → Bool)
    (hm : ∀ w p, MeasurableSet {x | passes x w p = true})
    (hcharge : ∀ᵐ x ∂allLabelLaw d g,
      ENNReal.ofReal ((UpperMass.rejectedMass density (passes x) ps []).1 /
        UpperMass.sieveProduct density ps) ≤ upperPrefixEnvelope d K g s x) :
    (∫ x, (UpperMass.rosserMass density (passes x) ps []).1 ∂allLabelLaw d g) ≤
      UpperMass.sieveProduct density ps * upperFunction s := by
  let := allLabelLaw_probability d g hg hg'
  let P := UpperMass.sieveProduct density ps
  let R := fun x => (UpperMass.rosserMass density (passes x) ps []).1
  have hi : Integrable R (allLabelLaw d g) := (integrable_rosserMass _ _ _ hm ps []).1
  have hp : 0 < P := hprod
  have h := realCharge_le (allLabelLaw d g) (fun x => (R x-P)/P)
    ((hi.sub (integrable_const P)).div_const P) (upperPrefixEnvelope d K g s)
    (by simpa only [R,P,fun x => (UpperMass.firstRejectionDecomposition density (passes x) ps []).1]
        using hcharge)
    (upperFunction s - 1) (sub_nonneg.mpr (upperFunction_ge_one hs))
    (upperExpectedCharge_le d K g hg hg' s hs)
  rw [integral_div,integral_sub hi (integrable_const P),integral_const] at h
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h
  change (∫ x, R x ∂allLabelLaw d g) ≤ P * upperFunction s
  nlinarith [(div_le_iff₀ hp).mp h]

theorem lowerRealMass_le {α : Type*} (d K : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hg' : ∀ i, g i < 1) (s : ℝ) (hs : 2 ≤ s) (density : α → ℝ) (ps : List α)
    (hprod : 0 < UpperMass.sieveProduct density ps)
    (passes : (Fin d → ℝ) → List α → α → Bool)
    (hm : ∀ w p, MeasurableSet {x | passes x w p = true})
    (hcharge : ∀ᵐ x ∂allLabelLaw d g,
      ENNReal.ofReal ((UpperMass.rejectedMass density (passes x) ps []).2 /
        UpperMass.sieveProduct density ps) ≤ lowerPrefixEnvelope d K g s x) :
    UpperMass.sieveProduct density ps * lowerFunction s ≤
      ∫ x, (UpperMass.rosserMass density (passes x) ps []).2 ∂allLabelLaw d g := by
  let := allLabelLaw_probability d g hg hg'
  let P := UpperMass.sieveProduct density ps
  let R := fun x => (UpperMass.rosserMass density (passes x) ps []).2
  have hi : Integrable R (allLabelLaw d g) := (integrable_rosserMass _ _ _ hm ps []).2
  have hp : 0 < P := hprod
  have h := realCharge_le (allLabelLaw d g) (fun x => (P-R x)/P)
    (((integrable_const P).sub hi).div_const P) (lowerPrefixEnvelope d K g s)
    (by simpa only [R,P,fun x => (UpperMass.firstRejectionDecomposition density (passes x) ps []).2]
        using hcharge)
    (1-lowerFunction s) (sub_nonneg.mpr (lowerFunction_bounds hs).2)
    (lowerExpectedCharge_le d K g hg hg' s hs)
  rw [integral_div,integral_sub (integrable_const P) hi,integral_const] at h
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h
  change P * lowerFunction s ≤ ∫ x, R x ∂allLabelLaw d g
  nlinarith [(div_le_iff₀ hp).mp h]

end
end ChenSections.UpperMassProof
