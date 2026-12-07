import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part0
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part1
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part2
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part3
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part4
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part5
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part6
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part7
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part8
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part9
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part10
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part11
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part12
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part13
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part14
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part15
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part16
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part17
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part18
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part19
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part20
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part21
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part22
import SprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part23

namespace UnifiedSievePilot

open scoped BigOperators

theorem sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293 :
    ordinaryChordRows073076MarkedBandSpectralCertificate 293 sprintChordRow074OrdinaryLowSub8MarkedBandAt293 sprintChordRow074OrdinaryLowSub8MarkedSpectrumAt293 := by
  intro index
  change sprintChordRow074OrdinaryLowSub8MarkedSpectralWindowCheck293 index
  have indexBound := index.isLt
  by_cases within0 : index.val < 16
  · let localIndex : Fin 16 := ⟨index.val - 0, by omega⟩
    have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part0 localIndex
    have localBound := localIndex.isLt
    have equal : (⟨0 + localIndex.val, by omega⟩ : Fin 384) = index :=
      Fin.ext (by dsimp [localIndex]; omega)
    exact equal ▸ checked
  ·
    by_cases within1 : index.val < 32
    · let localIndex : Fin 16 := ⟨index.val - 16, by omega⟩
      have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part1 localIndex
      have localBound := localIndex.isLt
      have equal : (⟨16 + localIndex.val, by omega⟩ : Fin 384) = index :=
        Fin.ext (by dsimp [localIndex]; omega)
      exact equal ▸ checked
    ·
      by_cases within2 : index.val < 48
      · let localIndex : Fin 16 := ⟨index.val - 32, by omega⟩
        have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part2 localIndex
        have localBound := localIndex.isLt
        have equal : (⟨32 + localIndex.val, by omega⟩ : Fin 384) = index :=
          Fin.ext (by dsimp [localIndex]; omega)
        exact equal ▸ checked
      ·
        by_cases within3 : index.val < 64
        · let localIndex : Fin 16 := ⟨index.val - 48, by omega⟩
          have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part3 localIndex
          have localBound := localIndex.isLt
          have equal : (⟨48 + localIndex.val, by omega⟩ : Fin 384) = index :=
            Fin.ext (by dsimp [localIndex]; omega)
          exact equal ▸ checked
        ·
          by_cases within4 : index.val < 80
          · let localIndex : Fin 16 := ⟨index.val - 64, by omega⟩
            have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part4 localIndex
            have localBound := localIndex.isLt
            have equal : (⟨64 + localIndex.val, by omega⟩ : Fin 384) = index :=
              Fin.ext (by dsimp [localIndex]; omega)
            exact equal ▸ checked
          ·
            by_cases within5 : index.val < 96
            · let localIndex : Fin 16 := ⟨index.val - 80, by omega⟩
              have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part5 localIndex
              have localBound := localIndex.isLt
              have equal : (⟨80 + localIndex.val, by omega⟩ : Fin 384) = index :=
                Fin.ext (by dsimp [localIndex]; omega)
              exact equal ▸ checked
            ·
              by_cases within6 : index.val < 112
              · let localIndex : Fin 16 := ⟨index.val - 96, by omega⟩
                have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part6 localIndex
                have localBound := localIndex.isLt
                have equal : (⟨96 + localIndex.val, by omega⟩ : Fin 384) = index :=
                  Fin.ext (by dsimp [localIndex]; omega)
                exact equal ▸ checked
              ·
                by_cases within7 : index.val < 128
                · let localIndex : Fin 16 := ⟨index.val - 112, by omega⟩
                  have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part7 localIndex
                  have localBound := localIndex.isLt
                  have equal : (⟨112 + localIndex.val, by omega⟩ : Fin 384) = index :=
                    Fin.ext (by dsimp [localIndex]; omega)
                  exact equal ▸ checked
                ·
                  by_cases within8 : index.val < 144
                  · let localIndex : Fin 16 := ⟨index.val - 128, by omega⟩
                    have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part8 localIndex
                    have localBound := localIndex.isLt
                    have equal : (⟨128 + localIndex.val, by omega⟩ : Fin 384) = index :=
                      Fin.ext (by dsimp [localIndex]; omega)
                    exact equal ▸ checked
                  ·
                    by_cases within9 : index.val < 160
                    · let localIndex : Fin 16 := ⟨index.val - 144, by omega⟩
                      have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part9 localIndex
                      have localBound := localIndex.isLt
                      have equal : (⟨144 + localIndex.val, by omega⟩ : Fin 384) = index :=
                        Fin.ext (by dsimp [localIndex]; omega)
                      exact equal ▸ checked
                    ·
                      by_cases within10 : index.val < 176
                      · let localIndex : Fin 16 := ⟨index.val - 160, by omega⟩
                        have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part10 localIndex
                        have localBound := localIndex.isLt
                        have equal : (⟨160 + localIndex.val, by omega⟩ : Fin 384) = index :=
                          Fin.ext (by dsimp [localIndex]; omega)
                        exact equal ▸ checked
                      ·
                        by_cases within11 : index.val < 192
                        · let localIndex : Fin 16 := ⟨index.val - 176, by omega⟩
                          have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part11 localIndex
                          have localBound := localIndex.isLt
                          have equal : (⟨176 + localIndex.val, by omega⟩ : Fin 384) = index :=
                            Fin.ext (by dsimp [localIndex]; omega)
                          exact equal ▸ checked
                        ·
                          by_cases within12 : index.val < 208
                          · let localIndex : Fin 16 := ⟨index.val - 192, by omega⟩
                            have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part12 localIndex
                            have localBound := localIndex.isLt
                            have equal : (⟨192 + localIndex.val, by omega⟩ : Fin 384) = index :=
                              Fin.ext (by dsimp [localIndex]; omega)
                            exact equal ▸ checked
                          ·
                            by_cases within13 : index.val < 224
                            · let localIndex : Fin 16 := ⟨index.val - 208, by omega⟩
                              have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part13 localIndex
                              have localBound := localIndex.isLt
                              have equal : (⟨208 + localIndex.val, by omega⟩ : Fin 384) = index :=
                                Fin.ext (by dsimp [localIndex]; omega)
                              exact equal ▸ checked
                            ·
                              by_cases within14 : index.val < 240
                              · let localIndex : Fin 16 := ⟨index.val - 224, by omega⟩
                                have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part14 localIndex
                                have localBound := localIndex.isLt
                                have equal : (⟨224 + localIndex.val, by omega⟩ : Fin 384) = index :=
                                  Fin.ext (by dsimp [localIndex]; omega)
                                exact equal ▸ checked
                              ·
                                by_cases within15 : index.val < 256
                                · let localIndex : Fin 16 := ⟨index.val - 240, by omega⟩
                                  have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part15 localIndex
                                  have localBound := localIndex.isLt
                                  have equal : (⟨240 + localIndex.val, by omega⟩ : Fin 384) = index :=
                                    Fin.ext (by dsimp [localIndex]; omega)
                                  exact equal ▸ checked
                                ·
                                  by_cases within16 : index.val < 272
                                  · let localIndex : Fin 16 := ⟨index.val - 256, by omega⟩
                                    have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part16 localIndex
                                    have localBound := localIndex.isLt
                                    have equal : (⟨256 + localIndex.val, by omega⟩ : Fin 384) = index :=
                                      Fin.ext (by dsimp [localIndex]; omega)
                                    exact equal ▸ checked
                                  ·
                                    by_cases within17 : index.val < 288
                                    · let localIndex : Fin 16 := ⟨index.val - 272, by omega⟩
                                      have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part17 localIndex
                                      have localBound := localIndex.isLt
                                      have equal : (⟨272 + localIndex.val, by omega⟩ : Fin 384) = index :=
                                        Fin.ext (by dsimp [localIndex]; omega)
                                      exact equal ▸ checked
                                    ·
                                      by_cases within18 : index.val < 304
                                      · let localIndex : Fin 16 := ⟨index.val - 288, by omega⟩
                                        have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part18 localIndex
                                        have localBound := localIndex.isLt
                                        have equal : (⟨288 + localIndex.val, by omega⟩ : Fin 384) = index :=
                                          Fin.ext (by dsimp [localIndex]; omega)
                                        exact equal ▸ checked
                                      ·
                                        by_cases within19 : index.val < 320
                                        · let localIndex : Fin 16 := ⟨index.val - 304, by omega⟩
                                          have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part19 localIndex
                                          have localBound := localIndex.isLt
                                          have equal : (⟨304 + localIndex.val, by omega⟩ : Fin 384) = index :=
                                            Fin.ext (by dsimp [localIndex]; omega)
                                          exact equal ▸ checked
                                        ·
                                          by_cases within20 : index.val < 336
                                          · let localIndex : Fin 16 := ⟨index.val - 320, by omega⟩
                                            have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part20 localIndex
                                            have localBound := localIndex.isLt
                                            have equal : (⟨320 + localIndex.val, by omega⟩ : Fin 384) = index :=
                                              Fin.ext (by dsimp [localIndex]; omega)
                                            exact equal ▸ checked
                                          ·
                                            by_cases within21 : index.val < 352
                                            · let localIndex : Fin 16 := ⟨index.val - 336, by omega⟩
                                              have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part21 localIndex
                                              have localBound := localIndex.isLt
                                              have equal : (⟨336 + localIndex.val, by omega⟩ : Fin 384) = index :=
                                                Fin.ext (by dsimp [localIndex]; omega)
                                              exact equal ▸ checked
                                            ·
                                              by_cases within22 : index.val < 368
                                              · let localIndex : Fin 16 := ⟨index.val - 352, by omega⟩
                                                have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part22 localIndex
                                                have localBound := localIndex.isLt
                                                have equal : (⟨352 + localIndex.val, by omega⟩ : Fin 384) = index :=
                                                  Fin.ext (by dsimp [localIndex]; omega)
                                                exact equal ▸ checked
                                              ·
                                                let localIndex : Fin 16 := ⟨index.val - 368, by omega⟩
                                                have checked := sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293Part23 localIndex
                                                have localBound := localIndex.isLt
                                                have equal : (⟨368 + localIndex.val, by omega⟩ : Fin 384) = index :=
                                                  Fin.ext (by dsimp [localIndex]; omega)
                                                exact equal ▸ checked

set_option maxRecDepth 20000 in
theorem sprintChordRow074OrdinaryLowSub8MarkedSpectralWindowSum293 :
    (∑ index : Fin 384, markedSpectrumWindowValue (sprintChordRow074OrdinaryLowSub8MarkedSpectrumAt293 index)) =
      (sprintChordRow074OrdinaryLowSub8MarkedSpectrumBands293.map markedSpectrumWindowValue).sum := by
  have indices : (List.finRange 384).toFinset = Finset.univ := by ext; simp
  have distinct : (List.finRange 384).Nodup := by decide +kernel
  have entries : (List.finRange 384).map sprintChordRow074OrdinaryLowSub8MarkedSpectrumAt293 =
      sprintChordRow074OrdinaryLowSub8MarkedSpectrumBands293 := rfl
  rw [← indices, List.sum_toFinset _ distinct, ← entries, List.map_map]
  rfl

#print axioms sprintChordRow074OrdinaryLowSub8MarkedSpectralCertificate293
#print axioms sprintChordRow074OrdinaryLowSub8MarkedSpectralWindowSum293

end UnifiedSievePilot
