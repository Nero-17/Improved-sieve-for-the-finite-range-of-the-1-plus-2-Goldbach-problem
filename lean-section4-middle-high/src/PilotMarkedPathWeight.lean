import PilotMarkedProjectedWords
import PilotRosserCertificateRecursion

namespace UnifiedSievePilot

theorem markedNodeDenominator_eq_rootPrimeProduct (nodes : List MarkedScanNode) :
    markedNodeDenominator nodes = rootPrimeProduct (nodes.map MarkedScanNode.prime) := by
  simp only [markedNodeDenominator, rootPrimeProduct, List.map_map, Function.comp_def]

private theorem markedPathFactorDensity (nodes : List MarkedScanNode)
    (large : ∀ node ∈ nodes, 1 < node.prime) :
    (markedNodeDenominator nodes : ℝ) *
      ((nodes.map MarkedScanNode.prime).map rootPrimeDensity).prod = 1 := by
  induction nodes with
  | nil => simp [markedNodeDenominator]
  | cons node rest ih =>
    have headLarge := large node (by simp)
    have realLarge : (1 : ℝ) < (node.prime : ℝ) := by exact_mod_cast headLarge
    have realNe := (sub_pos.mpr realLarge).ne'
    have tailLarge : ∀ chosen ∈ rest, 1 < chosen.prime :=
      fun chosen included => large chosen (List.mem_cons_of_mem _ included)
    have classicalFactor :
        (markedNodeDenominator (node :: rest) : ℝ) =
          ((node.prime : ℝ) - 1) * (markedNodeDenominator rest : ℝ) := by
      change (↑((node.prime - 1) * markedNodeDenominator rest) : ℝ) = _
      simp only [Nat.cast_mul, Nat.cast_sub headLarge.le, Nat.cast_one]
    rw [classicalFactor]
    simp only [List.map_cons, List.prod_cons, rootPrimeDensity]
    calc
      _ = ((node.prime : ℝ) - 1) * (1 / ((node.prime : ℝ) - 1)) *
          ((markedNodeDenominator rest : ℝ) * ((rest.map MarkedScanNode.prime).map rootPrimeDensity).prod) := by
        ring
      _ = 1 := by
        rw [ih tailLarge, mul_one]
        field_simp [realNe]

theorem markedRootNodes_primeLarge (cap : ℕ) (node : MarkedScanNode)
    (member : node ∈ markedRootNodes cap) : 1 < node.prime := by
  have projected : node.prime ∈ (markedRootNodes cap).map MarkedScanNode.prime := List.mem_map_of_mem member
  rw [markedRootNodes_primes, List.mem_reverse] at projected
  have actual := (List.mem_filter.mp projected).2
  have known : 7 < node.prime ∧ node.prime.Prime := by simpa using actual
  omega

private theorem markedRootNodes_primeOverThree (cap : ℕ) (node : MarkedScanNode)
    (member : node ∈ markedRootNodes cap) : 3 < node.prime := by
  have projected : node.prime ∈ (markedRootNodes cap).map MarkedScanNode.prime := List.mem_map_of_mem member
  rw [markedRootNodes_primes, List.mem_reverse] at projected
  have actual := (List.mem_filter.mp projected).2
  have known : 7 < node.prime ∧ node.prime.Prime := by simpa using actual
  omega

theorem markedNodeDenominator_root (cap : ℕ) :
    markedNodeDenominator (markedRootNodes cap) = rootPrimeProduct (rootPrimes cap) := by
  rw [markedNodeDenominator_eq_rootPrimeProduct, markedRootNodes_primes]
  simp [rootPrimeProduct, List.map_reverse, List.prod_reverse]

theorem markedSamplePath_principal {cap possible certain : ℕ}
    {path : List MarkedScanNode × MarkedScanState}
    (member : path ∈ markedSamplePaths cap possible certain) :
    path.2.depth = (markedPathWord path).length ∧
      (path.2.principal : ℝ) =
        (rootPrimeProduct (rootPrimes cap) : ℝ) *
          (((markedPathWord path).map rootPrimeDensity).prod) := by
  have first : (markedStartingState (rootPrimeProduct (rootPrimes cap))).principal =
      markedNodeDenominator (markedRootNodes cap) * 1 := by
    rw [markedNodeDenominator_root, mul_one]
    rfl
  have second : (markedStartingState (rootPrimeProduct (rootPrimes cap))).absolute =
      markedNodeDenominator (markedRootNodes cap) * 1 * 1 := by
    rw [markedNodeDenominator_root, mul_one, mul_one]
    rfl
  have explicit : path ∈ markedAdmittedPaths possible certain (markedRootNodes cap)
      (markedStartingState (rootPrimeProduct (rootPrimes cap))) := member
  obtain ⟨depth, mass, _⟩ :=
    markedAdmittedPaths_exact_weights possible certain (markedRootNodes_primeLarge cap) first second explicit
  have projected : path.1.Sublist (markedRootNodes cap) :=
    markedAdmittedPaths_sublist possible certain explicit
  have cancel := markedPathFactorDensity path.1
    (fun node inPath => markedRootNodes_primeLarge cap node (projected.subset inPath))
  have common :
      (path.2.principal : ℝ) * (markedNodeDenominator path.1 : ℝ) =
        (rootPrimeProduct (rootPrimes cap) : ℝ) := by exact_mod_cast mass
  constructor
  · simpa [markedPathWord, markedStartingState] using depth
  · calc
      _ = (path.2.principal : ℝ) * ((markedNodeDenominator path.1 : ℝ) *
          ((path.1.map MarkedScanNode.prime).map rootPrimeDensity).prod) := by rw [cancel, mul_one]
      _ = _ := by rw [← mul_assoc, common]; rfl

private theorem markedPathConductorDensity (nodes : List MarkedScanNode)
    (large : ∀ node ∈ nodes, 3 < node.prime) :
    (markedNodeConductorNumerator nodes : ℝ) *
      ((nodes.map MarkedScanNode.prime).map rootPrimeDensity).prod =
        ((nodes.map MarkedScanNode.prime).map (fun p => 1 - 2 * rootPrimeDensity p)).prod := by
  induction nodes with
  | nil => simp [markedNodeConductorNumerator]
  | cons node rest ih =>
    have upper := large node (by simp)
    have realLarge : (3 : ℝ) < node.prime := by exact_mod_cast upper
    have positive : 0 < (node.prime : ℝ) - 1 := by linarith
    have tailLarge : ∀ chosen ∈ rest, 3 < chosen.prime :=
      fun chosen included => large chosen (List.mem_cons_of_mem _ included)
    have top :
        (markedNodeConductorNumerator (node :: rest) : ℝ) =
          ((node.prime : ℝ) - 3) * (markedNodeConductorNumerator rest : ℝ) := by
      change (↑((node.prime - 3) * markedNodeConductorNumerator rest) : ℝ) = _
      simp only [Nat.cast_mul, Nat.cast_sub upper.le, Nat.cast_ofNat]
    have localFactor : ((node.prime : ℝ) - 3) * rootPrimeDensity node.prime =
        1 - 2 * rootPrimeDensity node.prime := by
      unfold rootPrimeDensity
      field_simp [positive.ne']
      <;> ring
    rw [top]
    simp only [List.map_cons, List.prod_cons, ← localFactor, ← ih tailLarge]
    ring

theorem markedSamplePath_absolute {cap possible certain : ℕ}
    {path : List MarkedScanNode × MarkedScanState}
    (member : path ∈ markedSamplePaths cap possible certain) :
      (path.2.absolute : ℝ) =
        (rootPrimeProduct (rootPrimes cap) : ℝ) *
          ((markedPathWord path).map (fun p => 1 - 2 * rootPrimeDensity p)).prod := by
  have first : (markedStartingState (rootPrimeProduct (rootPrimes cap))).principal =
      markedNodeDenominator (markedRootNodes cap) * 1 := by
    rw [markedNodeDenominator_root, mul_one]
    rfl
  have second : (markedStartingState (rootPrimeProduct (rootPrimes cap))).absolute =
      markedNodeDenominator (markedRootNodes cap) * 1 * 1 := by
    rw [markedNodeDenominator_root, mul_one, mul_one]
    rfl
  have explicit : path ∈ markedAdmittedPaths possible certain (markedRootNodes cap)
      (markedStartingState (rootPrimeProduct (rootPrimes cap))) := member
  obtain ⟨_, _, mass⟩ :=
    markedAdmittedPaths_exact_weights possible certain (markedRootNodes_primeLarge cap) first second explicit
  have projected : path.1.Sublist (markedRootNodes cap) :=
    markedAdmittedPaths_sublist possible certain explicit
  have cancel := markedPathFactorDensity path.1
    (fun node inPath => markedRootNodes_primeLarge cap node (projected.subset inPath))
  have factored := markedPathConductorDensity path.1
    (fun node inPath => markedRootNodes_primeOverThree cap node (projected.subset inPath))
  have common :
      (path.2.absolute : ℝ) * (markedNodeDenominator path.1 : ℝ) =
        (rootPrimeProduct (rootPrimes cap) : ℝ) * (markedNodeConductorNumerator path.1 : ℝ) := by
    exact_mod_cast mass
  calc
    _ = (path.2.absolute : ℝ) * ((markedNodeDenominator path.1 : ℝ) *
        ((path.1.map MarkedScanNode.prime).map rootPrimeDensity).prod) := by rw [cancel, mul_one]
    _ = _ := by rw [← mul_assoc, common, mul_assoc, factored]; rfl

theorem markedSamplePath_gates {cap possible certain : ℕ}
    {path : List MarkedScanNode × MarkedScanState}
    (member : path ∈ markedSamplePaths cap possible certain)
    (word : List RootCorner) (copied : path.1 = word.map
      (markedScanNodeFor (32 * rootPrimeProduct (rootPrimes cap)))) (roundUp : Bool) :
    markedGateVector roundUp path.2 =
      (List.range 16).map fun part =>
        markedSupportGate (32 * rootPrimeProduct (rootPrimes cap)) true roundUp part word 0 0 0 0 := by
  have explicit : path ∈ markedAdmittedPaths possible certain (markedRootNodes cap)
      (markedStartingState (rootPrimeProduct (rootPrimes cap))) := member
  rw [markedAdmittedPaths_state_eq possible certain explicit, copied]
  cases roundUp
  · exact markedFoldWord_gateVector _ false word (markedStartingState (rootPrimeProduct (rootPrimes cap)))
      (fun _ => 0) rfl
  · exact markedFoldWord_gateVector _ true word (markedStartingState (rootPrimeProduct (rootPrimes cap)))
      (fun _ => 0) rfl

#print axioms markedSamplePath_principal
#print axioms markedSamplePath_gates
#print axioms markedSamplePath_absolute

end UnifiedSievePilot
