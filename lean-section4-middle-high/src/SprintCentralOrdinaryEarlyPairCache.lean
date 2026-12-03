import SprintCentralOrdinaryEarlyFrozenRows

namespace UnifiedSievePilot

open ChenSections.LowerRowProof

set_option maxRecDepth 8192

noncomputable section

private structure CentralEarlyPairTicks where
  left : ℕ
  right : ℕ
  count : ℕ
  harmonicLo : ℕ
  harmonicHi : ℕ
  cubeLo : ℕ
  cubeHi : ℕ

private def centralEarlyPairTicks_table : List CentralEarlyPairTicks :=
  [⟨31,59,6,13176675769831,13176675769832,8314804978,8314804979⟩,
   ⟨59,109,12,14348344124461,14348344124462,2645795012,2645795013⟩,
   ⟨109,179,12,8204396071441,8204396071442,456271821,456271822⟩,
   ⟨179,257,14,6453925671339,6453925671340,150534110,150534111⟩,
   ⟨257,383,21,6615668788850,6615668788851,73578114,73578115⟩,
   ⟨383,631,39,7811981949991,7811981949992,37415749,37415750⟩,
   ⟨631,941,45,5805116438045,5805116438046,10837112,10837113⟩,
   ⟨941,1429,66,5691333915997,5691333915998,4792862,4792863⟩,
   ⟨1429,2213,104,5852883410606,5852883410607,2123599,2123600⟩,
   ⟨2213,3301,134,4955427663777,4955427663778,760174,760175⟩,
   ⟨3301,4603,159,4076696117510,4076696117511,290447,290448⟩]

private def centralEarlyPairTicks_ok (row : CentralEarlyPairTicks) : Bool :=
  let harmonic := centralEarlyPairBlockHarmonicRat row.left row.right
  let cube := centralEarlyFrozenCubeRat row.left row.right
  decide ((centralEarlyPairBlockList row.left row.right).length = row.count ∧
    (row.harmonicLo : ℚ) / 10^14 ≤ harmonic ∧ harmonic ≤ (row.harmonicHi : ℚ) / 10^14 ∧
    (row.cubeLo : ℚ) / 10^14 ≤ cube ∧ cube ≤ (row.cubeHi : ℚ) / 10^14)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyPairTicks_checked :
    centralEarlyPairTicks_table.all centralEarlyPairTicks_ok = true := by decide +kernel

abbrev CentralEarlyPairStats (left right : ℕ) :=
  Bound ((centralEarlyPairBlock left right).card : ℝ) ×
    Bound (centralEarlyPairBlockHarmonic (centralEarlyPairBlock left right)) ×
    Bound (centralEarlyFrozenCube left right)

abbrev CentralEarlyPairStats.count {left right : ℕ} (stats : CentralEarlyPairStats left right) :=
  stats.1

abbrev CentralEarlyPairStats.harmonic {left right : ℕ} (stats : CentralEarlyPairStats left right) :=
  stats.2.1

abbrev CentralEarlyPairStats.cube {left right : ℕ} (stats : CentralEarlyPairStats left right) :=
  stats.2.2

private def centralEarlyPairStats_of_ticks (row : CentralEarlyPairTicks)
    (checked : centralEarlyPairTicks_ok row = true) : CentralEarlyPairStats row.left row.right := by
  have actual := of_decide_eq_true checked
  change (centralEarlyPairBlockList row.left row.right).length = row.count ∧
    (row.harmonicLo : ℚ) / 10^14 ≤ centralEarlyPairBlockHarmonicRat row.left row.right ∧
    centralEarlyPairBlockHarmonicRat row.left row.right ≤ (row.harmonicHi : ℚ) / 10^14 ∧
    (row.cubeLo : ℚ) / 10^14 ≤ centralEarlyFrozenCubeRat row.left row.right ∧
    centralEarlyFrozenCubeRat row.left row.right ≤ (row.cubeHi : ℚ) / 10^14 at actual
  obtain ⟨count, harmonicLo, harmonicHi, cubeLo, cubeHi⟩ := actual
  refine ⟨(Bound.exact (row.count : ℚ)).transport ?_, ⟨(row.harmonicLo : ℚ) / 10^14,
    (row.harmonicHi : ℚ) / 10^14, true, ?_⟩, ⟨(row.cubeLo : ℚ) / 10^14,
    (row.cubeHi : ℚ) / 10^14, true, ?_⟩⟩
  · rw [centralEarlyPairBlockList_card, count, Rat.cast_natCast]
  · intro _
    rw [← centralEarlyPairBlockHarmonicRat_cast]
    exact ⟨(Rat.cast_le (K := ℝ)).mpr harmonicLo, (Rat.cast_le (K := ℝ)).mpr harmonicHi⟩
  · intro _
    rw [← centralEarlyFrozenCubeRat_cast]
    exact ⟨(Rat.cast_le (K := ℝ)).mpr cubeLo, (Rat.cast_le (K := ℝ)).mpr cubeHi⟩

private def centralEarlyPairStats_lookup (left right : ℕ)
    (rows : List CentralEarlyPairTicks) (checked : rows.all centralEarlyPairTicks_ok = true) :
    Option (CentralEarlyPairStats left right) :=
  match rows with
  | [] => none
  | row :: rest =>
    have good : centralEarlyPairTicks_ok row = true ∧ rest.all centralEarlyPairTicks_ok = true :=
      Bool.and_eq_true_iff.mp checked
    if key : row.left = left ∧ row.right = right then
      some (by
        have data := centralEarlyPairStats_of_ticks row good.1
        rwa [key.1, key.2] at data)
    else centralEarlyPairStats_lookup left right rest good.2

/-- The common full blocks use independently checked outward ticks.
The genuine partial block continues to read the prime bitmap directly. -/
def centralEarlyCachedPairStats (left right : ℕ) : CentralEarlyPairStats left right :=
  (centralEarlyPairStats_lookup left right centralEarlyPairTicks_table centralEarlyPairTicks_checked).getD
    ⟨centralEarlyPairBlockCountBound left right, centralEarlyPairBlockHarmonicBound left right,
      centralEarlyFrozenCubeBound left right⟩

#print axioms centralEarlyCachedPairStats

end
end UnifiedSievePilot
