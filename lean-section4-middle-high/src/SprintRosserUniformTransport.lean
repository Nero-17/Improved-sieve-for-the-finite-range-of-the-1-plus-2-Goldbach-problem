import SprintRosserUniformLaw

namespace UnifiedSievePilot

open MeasureTheory

noncomputable section

theorem integral_rosserMergeUniformDraw (prime : ℕ) (coordinates : Finset ℕ)
    (disjoint : Disjoint ({prime} : Finset ℕ) coordinates)
    (f : (↥(({prime} : Finset ℕ) ∪ coordinates) → ℝ) → ℝ) :
    (∫ input, f (rosserMergeUniformDraw prime coordinates disjoint input)
      ∂(rosserUnitDraw.prod (uniformLabelDraws coordinates))) =
      ∫ sample, f sample ∂uniformLabelDraws (({prime} : Finset ℕ) ∪ coordinates) := by
  classical
  letI : Unique ↥({prime} : Finset ℕ) :=
    ⟨⟨⟨prime, Finset.mem_singleton_self prime⟩⟩,
      fun p => Subtype.ext (Finset.mem_singleton.mp p.property)⟩
  refine (measurePreserving_rosserMergeUniformDraw prime coordinates disjoint).integral_comp ?_ f
  exact (((MeasurableEquiv.funUnique ↥({prime} : Finset ℕ) ℝ).symm.prodCongr
    (MeasurableEquiv.refl (↥coordinates → ℝ))).trans
      (MeasurableEquiv.piFinsetUnion (fun _ : ℕ => ℝ) disjoint)).measurableEmbedding

theorem sieveSample_rosserMergeUniformDraw_at_prime (prime : ℕ) (coordinates : Finset ℕ)
    (disjoint : Disjoint ({prime} : Finset ℕ) coordinates)
    (input : ℝ × (↥coordinates → ℝ)) :
    sieveSample (({prime} : Finset ℕ) ∪ coordinates)
      (rosserMergeUniformDraw prime coordinates disjoint input) prime = input.1 := by
  classical
  have member : prime ∈ ({prime} : Finset ℕ) ∪ coordinates := by simp
  rw [sieveSample, dite_eq_left member]
  unfold rosserMergeUniformDraw MeasurableEquiv.piFinsetUnion
  simp only [MeasurableEquiv.trans_apply]
  rw [← show Equiv.Finset.union ({prime} : Finset ℕ) coordinates disjoint
    (Sum.inl ⟨prime, Finset.mem_singleton_self prime⟩) = ⟨prime, member⟩ from
      Equiv.Finset.union_inl disjoint ⟨prime, Finset.mem_singleton_self prime⟩,
    MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem sieveSample_rosserMergeUniformDraw_at_tail (prime : ℕ) (coordinates : Finset ℕ)
    (disjoint : Disjoint ({prime} : Finset ℕ) coordinates)
    (input : ℝ × (↥coordinates → ℝ)) {tail : ℕ} (memberTail : tail ∈ coordinates) :
    sieveSample (({prime} : Finset ℕ) ∪ coordinates)
      (rosserMergeUniformDraw prime coordinates disjoint input) tail =
      sieveSample coordinates input.2 tail := by
  classical
  have member : tail ∈ ({prime} : Finset ℕ) ∪ coordinates := Finset.mem_union.mpr (Or.inr memberTail)
  rw [sieveSample, dite_eq_left member, sieveSample, dite_eq_left memberTail]
  unfold rosserMergeUniformDraw MeasurableEquiv.piFinsetUnion
  simp only [MeasurableEquiv.trans_apply]
  rw [← show Equiv.Finset.union ({prime} : Finset ℕ) coordinates disjoint
    (Sum.inr ⟨tail, memberTail⟩) = ⟨tail, member⟩ from
      Equiv.Finset.union_inr disjoint ⟨tail, memberTail⟩,
    MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

#print axioms integral_rosserMergeUniformDraw
#print axioms sieveSample_rosserMergeUniformDraw_at_prime
#print axioms sieveSample_rosserMergeUniformDraw_at_tail

end

end UnifiedSievePilot
