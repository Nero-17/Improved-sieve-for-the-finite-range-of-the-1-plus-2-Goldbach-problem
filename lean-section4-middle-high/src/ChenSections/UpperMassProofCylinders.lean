import ChenSections.UpperMassProofLabels

/-! Marginals of the full independent label law and finite integration of
first-rejection cylinders of varying dimensions. -/

namespace ChenSections.UpperMassProof

noncomputable section

open MeasureTheory Set
open scoped ENNReal

theorem coordinateProjection {d n : ℕ} (μ : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (a : Fin n → Fin d) (ha : Function.Injective a) :
    Measure.map (fun x : Fin d → ℝ => fun k => x (a k)) (Measure.pi μ) =
      Measure.pi (fun k => μ (a k)) := by
  classical
  symm
  apply Measure.pi_eq
  intro B hB
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hB)]
  let A := fun i : Fin d => if h : ∃ k, a k = i then B h.choose else univ
  have atImage (k : Fin n) : A (a k) = B k := by
    have h : ∃ j, a j = a k := ⟨k,rfl⟩
    simp only [A, dite_eq_left h]
    rw [ha h.choose_spec]
  have atOther (i : Fin d) (hi : i ∉ Finset.univ.image a) : A i = univ := by
    have h : ¬ ∃ k, a k=i := by simpa using hi
    simp [A,h]
  have hpre : (fun x : Fin d → ℝ => fun k => x (a k)) ⁻¹' univ.pi B = univ.pi A := by
    ext x
    constructor
    · intro hx i _
      by_cases h : ∃ k, a k = i
      · obtain ⟨k,rfl⟩ := h
        rw [atImage]
        exact hx k (mem_univ k)
      · simp [A,h]
    · intro hx k _
      simpa only [atImage] using hx (a k) (mem_univ _)
  rw [hpre, Measure.pi_pi]
  calc
    _ = ∏ i ∈ Finset.univ.image a, μ i (A i) :=
      (Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => by simp [atOther i hi])).symm
    _ = _ := by rw [Finset.prod_image (fun _ _ _ _ h => ha h)]; simp only [atImage]

/-- Integration over all prime labels gives exactly the finite sum of the
event probabilities on the selected coordinates. Each event can have a
different arity; unused coordinates integrate to one. -/
theorem cylinderIntegral {d : ℕ} {ι : Type*} (μ : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (I : Finset ι) (arity : ι → ℕ)
    (indices : ∀ i, Fin (arity i) → Fin d) (hinj : ∀ i ∈ I, Function.Injective (indices i))
    (weight : ι → ℝ≥0∞) (events : ∀ i, Set (Fin (arity i) → ℝ))
    (hm : ∀ i ∈ I, MeasurableSet (events i)) :
    (∫⁻ x : Fin d → ℝ, ∑ i ∈ I, weight i *
        (events i).indicator 1 (fun k => x (indices i k)) ∂(Measure.pi μ)) =
      ∑ i ∈ I, weight i * (Measure.pi (fun k => μ (indices i k))) (events i) := by
  classical
  have hproj (i : ι) : Measurable (fun x : Fin d → ℝ => fun k => x (indices i k)) := by fun_prop
  have hInd (i : ι) (hi : i ∈ I) : Measurable ((events i).indicator (1 : (Fin (arity i) → ℝ) → ℝ≥0∞)) :=
    (show Measurable (1 : (Fin (arity i) → ℝ) → ℝ≥0∞) from measurable_const).indicator (hm i hi)
  rw [lintegral_finsetSum I (f := fun i (x : Fin d → ℝ) =>
      weight i * (events i).indicator 1 (fun k => x (indices i k))) (fun i hi => measurable_const.mul
    ((hInd i hi).comp (hproj i)))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lintegral_const_mul (weight i) (f := fun x : Fin d → ℝ =>
    (events i).indicator 1 (fun k => x (indices i k))) ((hInd i hi).comp (hproj i))]
  congr 1
  rw [← lintegral_map (f := (events i).indicator (1 : (Fin (arity i) → ℝ) → ℝ≥0∞))
    (hInd i hi) (hproj i),
    coordinateProjection μ _ (hinj i hi), lintegral_indicator_one (hm i hi)]

end

end ChenSections.UpperMassProof
