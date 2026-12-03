import PilotMarkedPhysicalPruning

namespace UnifiedSievePilot

open scoped Classical

def markedPathWord (path : List MarkedScanNode × MarkedScanState) : List ℕ :=
  path.1.map MarkedScanNode.prime

def markedRootNodes (cap : ℕ) : List MarkedScanNode :=
  (rootCorners (rootPrimes cap) 1).reverse.map (markedScanNodeFor (32 * rootPrimeProduct (rootPrimes cap)))

theorem markedRootNodes_primes (cap : ℕ) :
    (markedRootNodes cap).map MarkedScanNode.prime = (rootPrimes cap).reverse := by
  unfold markedRootNodes
  simp only [List.map_map]
  change (rootCorners (rootPrimes cap) 1).reverse.map RootCorner.prime = _
  rw [List.map_reverse, markedRootCorners_map_primes]

theorem markedAllPaths_exists {nodes word : List MarkedScanNode} (chosen : word.Sublist nodes)
    (state : MarkedScanState) :
    ∃ path ∈ markedAllPaths nodes state, path.1 = word := by
  induction chosen generalizing state with
  | slnil => exact ⟨([], state), by simp [markedAllPaths], rfl⟩
  | cons node sublist ih =>
    obtain ⟨path, member, same⟩ := ih state
    exact ⟨path, List.mem_append_left _ member, same⟩
  | cons_cons node sublist ih =>
    unfold markedAllPaths
    obtain ⟨path, member, same⟩ := ih _
    refine ⟨(node :: path.1, path.2), List.mem_append_right _ ?_, congrArg (node :: ·) same⟩
    exact List.mem_map_of_mem member

theorem markedProjectedPaths_nodup (possible certain : ℕ) {nodes : List MarkedScanNode}
    (distinct : (nodes.map MarkedScanNode.prime).Nodup) (state : MarkedScanState) :
    ((markedAdmittedPaths possible certain nodes state).map markedPathWord).Nodup := by
  induction nodes generalizing state with
  | nil => simp [markedAdmittedPaths]
  | cons node tail ih =>
    obtain ⟨outside, tailDistinct⟩ := List.nodup_cons.mp distinct
    simp only [markedAdmittedPaths, List.map_append]
    split
    · have image (entries : List (List MarkedScanNode × MarkedScanState)) :
        ((entries.map fun path => (node :: path.1, path.2)).map markedPathWord) =
          (entries.map markedPathWord).map (node.prime :: ·) := by
        simp only [List.map_map]
        rfl
      rw [image]
      apply List.nodup_append.mpr
      refine ⟨ih tailDistinct _, (ih tailDistinct _).map (fun _ _ equal => (List.cons.inj equal).2), ?_⟩
      intro left inLeft right inRight equal
      subst right
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp inRight
      obtain ⟨path, inPaths, same⟩ := List.mem_map.mp inLeft
      have sub := (markedAdmittedPaths_sublist possible certain inPaths).map MarkedScanNode.prime
      apply outside (sub.subset _)
      show node.prime ∈ markedPathWord path
      rw [same]
      simp
    · simpa only [List.map_nil, List.append_nil] using ih tailDistinct state

theorem markedSamplePaths_words_nodup (cap possible certain : ℕ) :
    ((markedSamplePaths cap possible certain).map markedPathWord).Nodup := by
  apply markedProjectedPaths_nodup (nodes := markedRootNodes cap)
  rw [markedRootNodes_primes, List.nodup_reverse]
  exact List.Nodup.filter _ List.nodup_range

theorem markedSamplePath_word_sublist {cap possible certain : ℕ}
    {path : List MarkedScanNode × MarkedScanState} (member : path ∈ markedSamplePaths cap possible certain) :
    (markedPathWord path).Sublist (rootPrimes cap).reverse := by
  rw [← markedRootNodes_primes]
  exact (markedAdmittedPaths_sublist possible certain
    (show path ∈ markedAdmittedPaths possible certain (markedRootNodes cap)
      (markedStartingState (rootPrimeProduct (rootPrimes cap))) from member)).map MarkedScanNode.prime

theorem markedSamplePath_lift {cap possible certain : ℕ}
    {path : List MarkedScanNode × MarkedScanState} (member : path ∈ markedSamplePaths cap possible certain) :
    ∃ word : List RootCorner, word.Sublist (rootCorners (rootPrimes cap) 1).reverse ∧
      path.1 = word.map (markedScanNodeFor (32 * rootPrimeProduct (rootPrimes cap))) := by
  have sublist : path.1.Sublist (markedRootNodes cap) :=
    markedAdmittedPaths_sublist possible certain
      (show path ∈ markedAdmittedPaths possible certain (markedRootNodes cap)
        (markedStartingState (rootPrimeProduct (rootPrimes cap))) from member)
  exact List.sublist_map_iff.mp sublist

def markedSampleDivisors (cap possible certain : ℕ) : Finset (List ℕ) :=
  ((markedSamplePaths cap possible certain).map markedPathWord).toFinset

#print axioms markedSamplePaths_words_nodup
#print axioms markedSamplePath_lift

end UnifiedSievePilot
