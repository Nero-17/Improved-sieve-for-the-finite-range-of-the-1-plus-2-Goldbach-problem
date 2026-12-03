import SprintCentralOrdinaryLastPrimeMass

namespace UnifiedSievePilot

open Finset Real
open scoped BigOperators

noncomputable section

/-- Oppositely ordered nonnegative finite coordinates admit the weighted
product of their separate upper means. -/
theorem centralOrdinary_weighted_opposite_means {ι : Type*}
    (indices : Finset ι) (mass left right : ι → ℝ) {leftCap rightCap : ℝ}
    (massNonnegative : ∀ index ∈ indices, 0 ≤ mass index)
    (leftNonnegative : ∀ index ∈ indices, 0 ≤ left index)
    (rightNonnegative : ∀ index ∈ indices, 0 ≤ right index)
    (opposite : ∀ first ∈ indices, ∀ second ∈ indices,
      (left first - left second) * (right first - right second) ≤ 0)
    (leftCapNonnegative : 0 ≤ leftCap)
    (leftMean : (∑ index ∈ indices, mass index * left index) ≤
      (∑ index ∈ indices, mass index) * leftCap)
    (rightMean : (∑ index ∈ indices, mass index * right index) ≤
      (∑ index ∈ indices, mass index) * rightCap) :
    (∑ index ∈ indices, mass index * (left index * right index)) ≤
      (∑ index ∈ indices, mass index) * (leftCap * rightCap) := by
  let total := ∑ index ∈ indices, mass index
  let leftTotal := ∑ index ∈ indices, mass index * left index
  let rightTotal := ∑ index ∈ indices, mass index * right index
  let joint := ∑ index ∈ indices, mass index * (left index * right index)
  change joint ≤ total * (leftCap * rightCap)
  have nonnegative : 0 ≤ total := sum_nonneg massNonnegative
  by_cases zero : total = 0
  · have vanishes (index : ι) (member : index ∈ indices) : mass index = 0 :=
      le_antisymm (zero ▸ single_le_sum (fun i hi => massNonnegative i hi) member) (massNonnegative index member)
    have jointZero : joint = 0 := sum_eq_zero (fun i hi => by rw [vanishes i hi, zero_mul])
    rw [jointZero, zero, zero_mul]
  have positive := lt_of_le_of_ne nonnegative (Ne.symm zero)
  have doubleNonpositive :
      (∑ i ∈ indices, ∑ j ∈ indices, mass i * mass j *
        ((left i - left j) * (right i - right j))) ≤ 0 := by
    exact sum_nonpos (fun i hi => sum_nonpos (fun j hj =>
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (massNonnegative i hi) (massNonnegative j hj))
        (opposite i hi j hj)))
  have doubleExact :
      (∑ i ∈ indices, ∑ j ∈ indices, mass i * mass j *
        ((left i - left j) * (right i - right j))) = 2 * (total * joint - leftTotal * rightTotal) := by
    have row (i : ι) :
        (∑ j ∈ indices, mass i * mass j * ((left i - left j) * (right i - right j))) =
          mass i * (left i * right i) * total - mass i * left i * rightTotal -
            mass i * right i * leftTotal + mass i * joint := by
      calc
        _ = ∑ j ∈ indices, (mass i * (left i * right i) * mass j - mass i * left i * (mass j * right j) -
            mass i * right i * (mass j * left j) + mass i * (mass j * (left j * right j))) := by
          exact sum_congr rfl (fun j _ => by ring)
        _ = _ := by
          simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, total, leftTotal, rightTotal, joint]
    simp only [row, sum_add_distrib, sum_sub_distrib, ← sum_mul, total, leftTotal, rightTotal, joint]
    ring
  rw [doubleExact] at doubleNonpositive
  have rightTotalNonnegative : 0 ≤ rightTotal :=
    sum_nonneg (fun i hi => mul_nonneg (massNonnegative i hi) (rightNonnegative i hi))
  have product := mul_le_mul leftMean rightMean rightTotalNonnegative (mul_nonneg nonnegative leftCapNonnegative)
  change leftTotal * rightTotal ≤ _ at product
  apply le_of_mul_le_mul_left _ positive
  have normalized : total * (total * (leftCap * rightCap)) = (total * leftCap) * (total * rightCap) := by ring
  rw [normalized]
  linarith only [doubleNonpositive, product]

/-- A finite verified coordinate mean controls the endpoint chord after
multiplication by its directed slope. -/
theorem centralOrdinary_weighted_directed_chord {ι : Type*}
    (indices : Finset ι) (mass coordinate : ι → ℝ) {left right weight : ℝ} {value : ℝ → ℝ}
    (massNonnegative : ∀ index ∈ indices, 0 ≤ mass index)
    (inside : ∀ index ∈ indices, coordinate index ∈ Set.Icc left right)
    (endpoints : left < right) (convex : ConvexOn ℝ (Set.Icc left right) value)
    (mean : (value right - value left) * (∑ index ∈ indices, mass index * coordinate index) ≤
      (value right - value left) *
        ((∑ index ∈ indices, mass index) * ((1 - weight) * left + weight * right))) :
    (∑ index ∈ indices, mass index * value (coordinate index)) ≤
      (∑ index ∈ indices, mass index) * ((1 - weight) * value left + weight * value right) := by
  have widthPositive : 0 < right - left := sub_pos.mpr endpoints
  let slope := (value right - value left) / (right - left)
  have chord (x : ℝ) (member : x ∈ Set.Icc left right) :
      value x ≤ value left + slope * (x - left) := by
    let position := (x - left) / (right - left)
    have positionNonnegative : 0 ≤ position := div_nonneg (sub_nonneg.mpr member.1) widthPositive.le
    have positionAtMost : position ≤ 1 := (div_le_one widthPositive).mpr (sub_le_sub_right member.2 left)
    have blend : (1 - position) * left + position * right = x := by
      unfold position
      field_simp [widthPositive.ne']
      <;> ring
    have estimate := convex.2 (show left ∈ Set.Icc left right from ⟨le_rfl, endpoints.le⟩)
      (show right ∈ Set.Icc left right from ⟨endpoints.le, le_rfl⟩)
      (sub_nonneg.mpr positionAtMost) positionNonnegative (show (1 - position) + position = 1 by ring)
    simp only [smul_eq_mul, blend] at estimate
    apply estimate.trans_eq
    unfold slope position
    ring
  calc
    _ ≤ ∑ index ∈ indices, mass index * (value left + slope * (coordinate index - left)) :=
      sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (chord _ (inside i hi)) (massNonnegative i hi))
    _ = (∑ index ∈ indices, mass index) * (value left - slope * left) +
        slope * (∑ index ∈ indices, mass index * coordinate index) := by
      calc
        _ = ∑ i ∈ indices, (mass i * (value left - slope * left) + slope * (mass i * coordinate i)) :=
          sum_congr rfl (fun i _ => by ring)
        _ = _ := by rw [sum_add_distrib, sum_mul, mul_sum]
    _ ≤ (∑ index ∈ indices, mass index) * (value left - slope * left) +
        slope * ((∑ index ∈ indices, mass index) * ((1 - weight) * left + weight * right)) := by
      apply add_le_add le_rfl
      unfold slope
      simp only [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right mean widthPositive.le
    _ = _ := by unfold slope; field_simp [widthPositive.ne']; ring

#print axioms centralOrdinary_weighted_opposite_means
#print axioms centralOrdinary_weighted_directed_chord

end
end UnifiedSievePilot
