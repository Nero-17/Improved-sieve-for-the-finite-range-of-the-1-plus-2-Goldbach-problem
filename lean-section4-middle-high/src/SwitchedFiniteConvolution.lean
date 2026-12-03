import SwitchedFiniteBandWeights

namespace UnifiedSievePilot

open Finset

structure SwitchedFiniteHead where
  modulus : ℕ
  band : ℕ
  spacing : ℕ

def switchedFiniteHeads : List SwitchedFiniteHead :=
  [⟨1, 0, 1000000000000⟩, ⟨3, 13, 1000000000000⟩,
   ⟨5, 19, 466666666667⟩, ⟨7, 23, 314285714286⟩,
   ⟨15, 32, 466666666667⟩, ⟨21, 36, 314285714286⟩,
   ⟨35, 42, 146666666667⟩, ⟨105, 54, 146666666667⟩]

structure SwitchedBandTuple where
  radial : SwitchedFiniteBand
  selected : SwitchedFiniteBand
  left : SwitchedFiniteBand
  right : SwitchedFiniteBand

def SwitchedBandTuple.key (tuple : SwitchedBandTuple) : ℕ :=
  tuple.selected.key + tuple.left.key + tuple.right.key

def SwitchedBandTuple.mass (tuple : SwitchedBandTuple) : ℕ :=
  tuple.radial.radial * tuple.selected.selected * tuple.left.count * tuple.right.count

def SwitchedBandTuple.spacedMass (tuple : SwitchedBandTuple) : ℕ :=
  tuple.radial.radial * tuple.selected.selectedSpaced * tuple.left.countSpaced * tuple.right.countSpaced

def SwitchedBandTuple.allowed (tuple : SwitchedBandTuple) : Prop :=
  tuple.radial.least * tuple.selected.least * tuple.left.least ≤ 730 ∧
    tuple.radial.least * tuple.selected.least * tuple.right.least ≤ 730

instance (tuple : SwitchedBandTuple) : Decidable tuple.allowed := by
  unfold SwitchedBandTuple.allowed
  infer_instance

/-- Enumerate exactly the relaxed finite band tuples. The two conditions
are the lower-end versions of the physical Selberg constraints. -/
def switchedBandTuples : List SwitchedBandTuple :=
  switchedFiniteBands.flatMap fun radial =>
    switchedFiniteBands.flatMap fun selected =>
      if radial.least * selected.least ≤ 730 then
        switchedFiniteBands.flatMap fun left =>
          if radial.least * selected.least * left.least ≤ 730 then
            (switchedFiniteBands.filter fun right =>
              decide (radial.least * selected.least * right.least ≤ 730)).map
                (fun right => ⟨radial, selected, left, right⟩)
          else []
      else []

theorem mem_switchedBandTuples {tuple : SwitchedBandTuple} :
    tuple ∈ switchedBandTuples ↔
      tuple.radial ∈ switchedFiniteBands ∧ tuple.selected ∈ switchedFiniteBands ∧
        tuple.left ∈ switchedFiniteBands ∧ tuple.right ∈ switchedFiniteBands ∧ tuple.allowed := by
  rcases tuple with ⟨radial, selected, left, right⟩
  simp only [switchedBandTuples, List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, j, hj, h⟩
    by_cases commonBound : r.least * j.least ≤ 730
    · simp only [if_pos commonBound] at h
      obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp h
      by_cases leftBound : r.least * j.least * u.least ≤ 730
      · simp only [if_pos leftBound] at h
        obtain ⟨v, hv, equality⟩ := List.mem_map.mp h
        have rightBound := List.mem_filter.mp hv
        cases equality
        exact ⟨hr, hj, hu, rightBound.1, leftBound, of_decide_eq_true rightBound.2⟩
      · simp [leftBound] at h
    · simp [commonBound] at h
  · rintro ⟨hr, hj, hu, hv, leftBound, rightBound⟩
    have rightPositive : 1 ≤ right.least := by
      have allPositive : ∀ row ∈ switchedFiniteBands, 1 ≤ row.least := by decide +kernel
      exact allPositive right hv
    have commonBound : radial.least * selected.least ≤ 730 := by
      have intermediate : radial.least * selected.least ≤ radial.least * selected.least * right.least := by
        simpa only [mul_one] using Nat.mul_le_mul_left (radial.least * selected.least) rightPositive
      exact intermediate.trans rightBound
    refine ⟨radial, hr, selected, hj, ?_⟩
    rw [if_pos commonBound]
    apply List.mem_flatMap.mpr
    refine ⟨left, hu, ?_⟩
    rw [if_pos leftBound]
    exact List.mem_map.mpr ⟨right, List.mem_filter.mpr ⟨hv, decide_eq_true rightBound⟩, rfl⟩

def switchedCoreBandMass (key : ℕ) : ℕ :=
  ((switchedBandTuples.filter fun tuple => tuple.key == key).map SwitchedBandTuple.mass).sum

def switchedCoreBandSpacedMass (key : ℕ) : ℕ :=
  ((switchedBandTuples.filter fun tuple => tuple.key == key).map SwitchedBandTuple.spacedMass).sum

def switchedFiniteConvolutionMass (key : ℕ) : ℕ :=
  (switchedFiniteHeads.map fun head =>
    if head.band ≤ key then switchedCoreBandMass (key - head.band) else 0).sum

def switchedFiniteConvolutionSpacedMass (key : ℕ) : ℕ :=
  (switchedFiniteHeads.map fun head =>
    if head.band ≤ key then switchedCoreBandSpacedMass (key - head.band) * head.spacing else 0).sum

#print axioms mem_switchedBandTuples

end UnifiedSievePilot
