import SprintCentralWheelGrid

namespace UnifiedSievePilot

set_option maxRecDepth 16384

set_option maxHeartbeats 40000000 in
private theorem centralWheelCellBlock0 : ∀ offset : Fin 40,
    centralWheelGridCellCertified (0 * 40 + offset.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
private theorem centralWheelCellBlock1 : ∀ offset : Fin 40,
    centralWheelGridCellCertified (1 * 40 + offset.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
private theorem centralWheelCellBlock2 : ∀ offset : Fin 40,
    centralWheelGridCellCertified (2 * 40 + offset.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
private theorem centralWheelCellBlock3 : ∀ offset : Fin 40,
    centralWheelGridCellCertified (3 * 40 + offset.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
private theorem centralWheelCellBlock4 : ∀ offset : Fin 40,
    centralWheelGridCellCertified (4 * 40 + offset.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
private theorem centralWheelCellBlock5 : ∀ offset : Fin 40,
    centralWheelGridCellCertified (5 * 40 + offset.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
private theorem centralWheelCellBlock6 : ∀ offset : Fin 40,
    centralWheelGridCellCertified (6 * 40 + offset.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
private theorem centralWheelCellBlock7 : ∀ offset : Fin 40,
    centralWheelGridCellCertified (7 * 40 + offset.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
private theorem centralWheelCellBlock8 : ∀ offset : Fin 40,
    centralWheelGridCellCertified (8 * 40 + offset.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
private theorem centralWheelCellBlock9 : ∀ offset : Fin 40,
    centralWheelGridCellCertified (9 * 40 + offset.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
private theorem centralWheelCellBlock10 : ∀ offset : Fin 40,
    centralWheelGridCellCertified (10 * 40 + offset.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
private theorem centralWheelCellBlock11 : ∀ offset : Fin 40,
    centralWheelGridCellCertified (11 * 40 + offset.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
private theorem centralWheelCellBlock12 : ∀ offset : Fin 40,
    centralWheelGridCellCertified (12 * 40 + offset.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
private theorem centralWheelCellBlock13 : ∀ offset : Fin 40,
    centralWheelGridCellCertified (13 * 40 + offset.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
private theorem centralWheelCellBlock14 : ∀ offset : Fin 40,
    centralWheelGridCellCertified (14 * 40 + offset.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
private theorem centralWheelCellBlock15 : ∀ offset : Fin 40,
    centralWheelGridCellCertified (15 * 40 + offset.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
private theorem centralWheelCellBlock16 : ∀ offset : Fin 40,
    centralWheelGridCellCertified (16 * 40 + offset.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
private theorem centralWheelCellBlock17 : ∀ offset : Fin 40,
    centralWheelGridCellCertified (17 * 40 + offset.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
private theorem centralWheelCellBlock18 : ∀ offset : Fin 40,
    centralWheelGridCellCertified (18 * 40 + offset.val) := by
  decide +kernel

set_option maxHeartbeats 40000000 in
private theorem centralWheelCellBlock19 : ∀ offset : Fin 40,
    centralWheelGridCellCertified (19 * 40 + offset.val) := by
  decide +kernel

theorem centralWheelGridCells_verified {index : ℕ} (bound : index < 800) :
    centralWheelGridCellCertified index := by
  let block : Fin 20 := ⟨index / 40, by omega⟩
  let offset : Fin 40 := ⟨index % 40, Nat.mod_lt _ (by decide)⟩
  have all (block : Fin 20) (offset : Fin 40) :
      centralWheelGridCellCertified (block.val * 40 + offset.val) := by
    fin_cases block
    · exact centralWheelCellBlock0 offset
    · exact centralWheelCellBlock1 offset
    · exact centralWheelCellBlock2 offset
    · exact centralWheelCellBlock3 offset
    · exact centralWheelCellBlock4 offset
    · exact centralWheelCellBlock5 offset
    · exact centralWheelCellBlock6 offset
    · exact centralWheelCellBlock7 offset
    · exact centralWheelCellBlock8 offset
    · exact centralWheelCellBlock9 offset
    · exact centralWheelCellBlock10 offset
    · exact centralWheelCellBlock11 offset
    · exact centralWheelCellBlock12 offset
    · exact centralWheelCellBlock13 offset
    · exact centralWheelCellBlock14 offset
    · exact centralWheelCellBlock15 offset
    · exact centralWheelCellBlock16 offset
    · exact centralWheelCellBlock17 offset
    · exact centralWheelCellBlock18 offset
    · exact centralWheelCellBlock19 offset
  have partition : block.val * 40 + offset.val = index := by dsimp [block,offset]; omega
  simpa only [partition] using all block offset

#print axioms centralWheelGridCells_verified

end UnifiedSievePilot
