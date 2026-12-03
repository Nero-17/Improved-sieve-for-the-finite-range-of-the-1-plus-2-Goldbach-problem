import SwitchedSpectralEnvelope
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace UnifiedSievePilot

open Finset
open scoped Classical BigOperators

abbrev SwitchedConvolutionIndex := ℕ × ℕ × ℕ × ℕ

def switchedConvolutionSupported (radius : ℕ) (index : SwitchedConvolutionIndex) : Prop :=
  index.1 * index.2.1 * index.2.2.1 ≤ radius ∧ index.1 * index.2.1 * index.2.2.2 ≤ radius

def switchedConvolutionMap (f : ℕ → ℕ) (index : SwitchedConvolutionIndex) : SwitchedConvolutionIndex :=
  (f index.1, f index.2.1, f index.2.2.1, f index.2.2.2)

def switchedConvolutionKey (index : SwitchedConvolutionIndex) : ℕ :=
  index.2.1 + index.2.2.1 + index.2.2.2

def switchedConvolutionProduct (s : Finset ℕ) : Finset SwitchedConvolutionIndex := s ×ˢ (s ×ˢ (s ×ˢ s))

private theorem mem_fourfold {s : Finset ℕ} {index : SwitchedConvolutionIndex} :
    index ∈ switchedConvolutionProduct s ↔ index.1 ∈ s ∧ index.2.1 ∈ s ∧ index.2.2.1 ∈ s ∧ index.2.2.2 ∈ s := by
  simp only [switchedConvolutionProduct, Finset.mem_product]

noncomputable def switchedConvolutionProductMass (radial common left right : ℕ → ℝ) (index : SwitchedConvolutionIndex) : ℝ :=
  radial index.1 * common index.2.1 * left index.2.2.1 * right index.2.2.2

noncomputable def switchedConvolutionBandMass (support : Finset ℕ) (key : ℕ → ℕ) (mass : ℕ → ℝ) (band : ℕ) : ℝ :=
  ∑ n ∈ support.filter (fun n => key n = band), mass n

private theorem groupedFiber_eq (support : Finset ℕ) (key : ℕ → ℕ) (bands : SwitchedConvolutionIndex) :
    (switchedConvolutionProduct support).filter (fun index => switchedConvolutionMap key index = bands) =
      (support.filter (fun n => key n = bands.1)) ×ˢ
        ((support.filter (fun n => key n = bands.2.1)) ×ˢ
          ((support.filter (fun n => key n = bands.2.2.1)) ×ˢ
            (support.filter (fun n => key n = bands.2.2.2)))) := by
  ext index
  simp only [Finset.mem_filter, mem_fourfold, switchedConvolutionMap, Prod.ext_iff, Finset.mem_product]
  tauto

set_option maxHeartbeats 1200000 in
/-- Bound the positive mass of a physical conductor fiber by its four band
totals. The actual mixed inequalities are retained up to replacing each
divisor by the minimum of its own band. -/
theorem switchedConvolution_grouped_le (support : Finset ℕ) (key lower : ℕ → ℕ)
    (radial common left right : ℕ → ℝ) (radius bucket : ℕ)
    (bandMin : ∀ n ∈ support, lower (key n) ≤ n)
    (radialNonnegative : ∀ n ∈ support, 0 ≤ radial n)
    (commonNonnegative : ∀ n ∈ support, 0 ≤ common n)
    (leftNonnegative : ∀ n ∈ support, 0 ≤ left n)
    (rightNonnegative : ∀ n ∈ support, 0 ≤ right n) :
    (∑ index ∈ switchedConvolutionProduct support, if switchedConvolutionSupported radius index ∧ switchedConvolutionKey (switchedConvolutionMap key index) = bucket
      then switchedConvolutionProductMass radial common left right index else 0) ≤
    ∑ bands ∈ switchedConvolutionProduct (support.image key),
      if switchedConvolutionSupported radius (switchedConvolutionMap lower bands) ∧ switchedConvolutionKey bands = bucket then
        switchedConvolutionProductMass (switchedConvolutionBandMass support key radial) (switchedConvolutionBandMass support key common)
          (switchedConvolutionBandMass support key left) (switchedConvolutionBandMass support key right) bands else 0 := by
  have defined (index : SwitchedConvolutionIndex) (member : index ∈ switchedConvolutionProduct support) :
      switchedConvolutionMap key index ∈ switchedConvolutionProduct (support.image key) := by
    obtain ⟨withinRadial, withinCommon, withinLeft, withinRight⟩ := mem_fourfold.mp member
    exact mem_fourfold.mpr ⟨Finset.mem_image_of_mem _ withinRadial, Finset.mem_image_of_mem _ withinCommon,
      Finset.mem_image_of_mem _ withinLeft, Finset.mem_image_of_mem _ withinRight⟩
  rw [← Finset.sum_fiberwise_of_maps_to defined]
  apply Finset.sum_le_sum
  intro bands _
  by_cases bandSupport : switchedConvolutionSupported radius (switchedConvolutionMap lower bands) ∧ switchedConvolutionKey bands = bucket
  · rw [if_pos bandSupport]
    calc
      _ ≤ ∑ index ∈ (switchedConvolutionProduct support).filter (fun index => switchedConvolutionMap key index = bands),
          switchedConvolutionProductMass radial common left right index := by
        apply Finset.sum_le_sum
        intro index member
        obtain ⟨withinRadial, withinCommon, withinLeft, withinRight⟩ := mem_fourfold.mp (Finset.mem_filter.mp member).1
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg (mul_nonneg (radialNonnegative _ withinRadial)
            (commonNonnegative _ withinCommon)) (leftNonnegative _ withinLeft)) (rightNonnegative _ withinRight)
      _ = _ := by
        rw [groupedFiber_eq]
        simp only [Finset.sum_product, switchedConvolutionProductMass, switchedConvolutionBandMass]
        exact switchedBandMass_factor _ _ _ _ radial common left right
  · rw [if_neg bandSupport]
    have noItems (index : SwitchedConvolutionIndex) (member : index ∈
        (switchedConvolutionProduct support).filter (fun index => switchedConvolutionMap key index = bands)) :
        ¬(switchedConvolutionSupported radius index ∧ switchedConvolutionKey (switchedConvolutionMap key index) = bucket) := by
      intro actual
      obtain ⟨member, keyEq⟩ := Finset.mem_filter.mp member
      obtain ⟨withinRadial, withinCommon, withinLeft, withinRight⟩ := mem_fourfold.mp member
      have minimum := switchedBandSupport (bandMin _ withinRadial) (bandMin _ withinCommon)
        (bandMin _ withinLeft) (bandMin _ withinRight) actual.1.1 actual.1.2
      apply bandSupport
      rw [← keyEq]
      exact ⟨minimum, actual.2⟩
    calc
      _ = ∑ index ∈ (switchedConvolutionProduct support).filter (fun index => switchedConvolutionMap key index = bands), (0 : ℝ) := by
        apply Finset.sum_congr rfl
        intro index member
        rw [if_neg (noItems index member)]
      _ ≤ 0 := by simp

#print axioms switchedConvolution_grouped_le

end UnifiedSievePilot
