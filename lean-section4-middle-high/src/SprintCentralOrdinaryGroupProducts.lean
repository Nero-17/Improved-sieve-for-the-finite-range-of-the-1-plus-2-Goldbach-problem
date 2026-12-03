import SprintCentralOrdinaryGroupCoordinates

namespace UnifiedSievePilot

open Finset Set
open scoped BigOperators

noncomputable section

private theorem centralLast_group_endpoints_strict (group : Fin 3) :
    centralLastPrimeMaxCharge (centralLastPrimeGroupLeft group) <
      centralLastPrimeMaxCharge (centralLastPrimeGroupRight group) ∧
    tailLastPrimeReciprocalPrefix (centralLastPrimeGroupLeft group) <
      tailLastPrimeReciprocalPrefix (centralLastPrimeGroupRight group) := by
  fin_cases group <;> decide +kernel

/-- The actual finite prime group average uses the separate charge and
reciprocal endpoint chords. The order of the physical prime coordinates
justifies multiplying the two means. -/
theorem centralLast_group_product_of_convex (group : Fin 3)
    (chargePrice reciprocalPrice : ℝ → ℝ) :
    let letCharge (prime : ℕ) := (centralLastPrimeMaxCharge prime : ℝ)
    let letReciprocal (prime : ℕ) := (tailLastPrimeReciprocalPrefix prime : ℝ)
    let points (coordinate : ℕ → ℝ) := Set.Icc
      (coordinate (centralLastPrimeGroupLeft group)) (coordinate (centralLastPrimeGroupRight group))
    ConvexOn ℝ (points letCharge) chargePrice →
    MonotoneOn chargePrice (points letCharge) →
    (∀ x ∈ points letCharge, 0 ≤ chargePrice x) →
    ConvexOn ℝ (points letReciprocal) reciprocalPrice →
    AntitoneOn reciprocalPrice (points letReciprocal) →
    (∀ x ∈ points letReciprocal, 0 ≤ reciprocalPrice x) →
    let mean (f : ℕ → ℝ) :=
      (1 - (centralLastPrimeGroupWeight group : ℝ)) * f (centralLastPrimeGroupLeft group) +
        (centralLastPrimeGroupWeight group : ℝ) * f (centralLastPrimeGroupRight group)
    (∑ p ∈ centralLastPrimeGroup group, centralLastPrimeAveragedMass p *
      (chargePrice (letCharge p) * reciprocalPrice (letReciprocal p))) ≤
      (centralLastPrimeGroupCap group : ℝ) * (mean (chargePrice ∘ letCharge) * mean (reciprocalPrice ∘ letReciprocal)) := by
  intro letCharge letReciprocal points chargeConvex chargeIncreasing chargeNonnegative
    reciprocalConvex reciprocalDecreasing reciprocalNonnegative mean
  let indices := centralLastPrimeGroup group
  let left := centralLastPrimeGroupLeft group
  let right := centralLastPrimeGroupRight group
  let mass := centralLastPrimeAveragedMass
  let total := ∑ p ∈ indices, mass p
  let weight := (centralLastPrimeGroupWeight group : ℝ)
  have weightBounds : 0 ≤ weight ∧ weight ≤ 1 := by
    fin_cases group <;> norm_num [weight, centralLastPrimeGroupWeight]
  have endpoints := centralLast_group_endpoints_strict group
  have chargeOrder : letCharge left < letCharge right := Rat.cast_lt.mpr endpoints.1
  have reciprocalOrder : letReciprocal left < letReciprocal right := Rat.cast_lt.mpr endpoints.2
  have chargeReady (p : ℕ) (member : p ∈ indices) : letCharge p ∈ points letCharge :=
    centralLast_group_charge_coordinates member
  have reciprocalReady (p : ℕ) (member : p ∈ indices) : letReciprocal p ∈ points letReciprocal :=
    centralLast_group_reciprocal_coordinates member
  have leftCharge : letCharge left ∈ points letCharge := ⟨le_rfl, chargeOrder.le⟩
  have rightCharge : letCharge right ∈ points letCharge := ⟨chargeOrder.le, le_rfl⟩
  have leftReciprocal : letReciprocal left ∈ points letReciprocal := ⟨le_rfl, reciprocalOrder.le⟩
  have rightReciprocal : letReciprocal right ∈ points letReciprocal := ⟨reciprocalOrder.le, le_rfl⟩
  have chargeGrows := chargeIncreasing leftCharge rightCharge chargeOrder.le
  have reciprocalFalls := reciprocalDecreasing leftReciprocal rightReciprocal reciprocalOrder.le
  have massReady : ∀ p ∈ indices, 0 ≤ mass p := fun _ => centralLast_group_mass_nonnegative
  obtain ⟨massCap, chargeMean, reciprocalMean⟩ := centralLastPrimeGroup_moments group
  have chargeMeanReal : (∑ p ∈ indices, mass p * letCharge p) ≤ total * mean letCharge := by
    simpa only [mean, centralLastPrimeGroupChord, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one] using chargeMean
  have reciprocalMeanReal : total * mean letReciprocal ≤ ∑ p ∈ indices, mass p * letReciprocal p := by
    simpa only [mean, centralLastPrimeGroupChord, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one] using reciprocalMean
  have chargeChord := centralOrdinary_weighted_directed_chord indices mass letCharge
    (weight := weight) massReady chargeReady chargeOrder chargeConvex
    (mul_le_mul_of_nonneg_left chargeMeanReal (sub_nonneg.mpr chargeGrows))
  have reciprocalChord := centralOrdinary_weighted_directed_chord indices mass letReciprocal
    (weight := weight) massReady reciprocalReady reciprocalOrder reciprocalConvex
    (mul_le_mul_of_nonpos_left reciprocalMeanReal (sub_nonpos.mpr reciprocalFalls))
  have chargeCapNonnegative : 0 ≤ mean (chargePrice ∘ letCharge) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr weightBounds.2) (chargeNonnegative _ leftCharge))
      (mul_nonneg weightBounds.1 (chargeNonnegative _ rightCharge))
  have reciprocalCapNonnegative : 0 ≤ mean (reciprocalPrice ∘ letReciprocal) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr weightBounds.2) (reciprocalNonnegative _ leftReciprocal))
      (mul_nonneg weightBounds.1 (reciprocalNonnegative _ rightReciprocal))
  have opposite (p : ℕ) (pIn : p ∈ indices) (q : ℕ) (qIn : q ∈ indices) :
      (chargePrice (letCharge p) - chargePrice (letCharge q)) *
        (reciprocalPrice (letReciprocal p) - reciprocalPrice (letReciprocal q)) ≤ 0 := by
    have compared (p q : ℕ) (pIn : p ∈ indices) (qIn : q ∈ indices) (order : p ≤ q) :
        chargePrice (letCharge p) ≤ chargePrice (letCharge q) ∧
          reciprocalPrice (letReciprocal q) ≤ reciprocalPrice (letReciprocal p) := by
      obtain ⟨pPrime, pLarge, _, _, _⟩ := centralLast_group_physical pIn
      obtain ⟨qPrime, _, _, _, _⟩ := centralLast_group_physical qIn
      exact ⟨chargeIncreasing (chargeReady p pIn) (chargeReady q qIn)
        (Rat.cast_le.mpr (centralLast_charge_monotone pPrime qPrime (by omega) order)),
        reciprocalDecreasing (reciprocalReady p pIn) (reciprocalReady q qIn)
          (Rat.cast_le.mpr (centralLast_reciprocal_monotone order))⟩
    rcases le_total p q with order | order
    · obtain ⟨first, second⟩ := compared p q pIn qIn order
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr first) (sub_nonneg.mpr second)
    · obtain ⟨first, second⟩ := compared q p qIn pIn order
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr first) (sub_nonpos.mpr second)
  exact (centralOrdinary_weighted_opposite_means indices mass
    (chargePrice ∘ letCharge) (reciprocalPrice ∘ letReciprocal) massReady
    (fun p hp => chargeNonnegative _ (chargeReady p hp)) (fun p hp => reciprocalNonnegative _ (reciprocalReady p hp))
    opposite chargeCapNonnegative chargeChord reciprocalChord).trans
    (mul_le_mul_of_nonneg_right massCap (mul_nonneg chargeCapNonnegative reciprocalCapNonnegative))

#print axioms centralLast_group_product_of_convex

end
end UnifiedSievePilot
