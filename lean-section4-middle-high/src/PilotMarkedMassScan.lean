import PilotMarkedLabelTable

namespace UnifiedSievePilot

structure MarkedScanNode where
  prime : ℕ
  lower : List ℕ
  upper : List ℕ

def markedScanNodeFor (denominator : ℕ) (item : RootCorner) : MarkedScanNode :=
  ⟨item.prime, (List.range 16).map (markedSlabLower denominator item),
    (List.range 16).map fun step => markedSlabUpper denominator item (step + 1)⟩

private def markedScanNodes (primes : List ℕ) : List MarkedScanNode :=
  let denominator := 32 * rootPrimeProduct primes
  (rootCorners primes 1).reverse.map fun item =>
    ⟨item.prime, (List.range 16).map (markedSlabLower denominator item),
      (List.range 16).map fun step => markedSlabUpper denominator item (step + 1)⟩

structure MarkedScanState where
  depth : ℕ
  totalLower : ℕ
  totalUpper : ℕ
  gateLower : List ℕ
  gateUpper : List ℕ
  principal : ℕ
  absolute : ℕ

structure MarkedScanMass where
  positive : ℕ
  negative : ℕ
  absolute : ℕ
  deriving DecidableEq, Repr

private def MarkedScanMass.add (left right : MarkedScanMass) : MarkedScanMass :=
  ⟨left.positive + right.positive, left.negative + right.negative, left.absolute + right.absolute⟩

private def MarkedScanState.take (state : MarkedScanState) (node : MarkedScanNode) : MarkedScanState :=
  let tested := state.depth % 2 == 0
  let gateLower := if tested then
    node.lower.map fun label => max (state.gateLower.headD 0) (state.totalLower + 3 * label)
    else state.gateLower
  let gateUpper := if tested then
    node.upper.map fun label => max (state.gateUpper.getLastD 0) (state.totalUpper + 3 * label)
    else state.gateUpper
  ⟨state.depth + 1, state.totalLower + node.lower.headD 0, state.totalUpper + node.upper.getLastD 0,
    gateLower, gateUpper, state.principal / (node.prime - 1),
    (state.absolute / (node.prime - 1)) * (node.prime - 3)⟩

private def MarkedScanState.price (state : MarkedScanState) (possible certain : ℕ) : MarkedScanMass :=
  let possibleCount := (state.gateLower.filter fun gate => gate ≤ possible).length
  let certainCount := (state.gateUpper.filter fun gate => gate < certain).length
  ⟨if state.depth % 2 = 0 then state.principal * possibleCount else 0,
    if state.depth % 2 = 1 then state.principal * certainCount else 0,
    state.absolute * possibleCount⟩

/-- Greater upper gates are pruned before descending. The strict budget is
the largest level an admissible low mark can leave in the upper tail. -/
private def markedScan (possible certain : ℕ) : List MarkedScanNode → MarkedScanState → MarkedScanMass
  | [], state => state.price possible certain
  | node :: rest, state =>
    let skip := markedScan possible certain rest state
    let take := state.take node
    if take.gateLower.headD 0 < 3812500000 ∧ take.gateLower.headD 0 ≤ max possible certain then
      skip.add (markedScan possible certain rest take)
    else skip

private def markedCanDescend (possible certain : ℕ) (state : MarkedScanState) : Prop :=
  state.gateLower.headD 0 < 3812500000 ∧ state.gateLower.headD 0 ≤ max possible certain

/-- Keep the chosen word together with the exact terminal weights and slab
gates. The same strict prefix test controls the concrete numeric traversal. -/
def markedAdmittedPaths (possible certain : ℕ) :
    List MarkedScanNode → MarkedScanState → List (List MarkedScanNode × MarkedScanState)
  | [], state => [([], state)]
  | node :: rest, state =>
    let chosen := state.take node
    markedAdmittedPaths possible certain rest state ++
      if chosen.gateLower.headD 0 < 3812500000 ∧ chosen.gateLower.headD 0 ≤ max possible certain then
        (markedAdmittedPaths possible certain rest chosen).map fun path => (node :: path.1, path.2)
      else []

def markedPathPrice (possible certain : ℕ) (path : List MarkedScanNode × MarkedScanState) :
    MarkedScanMass := path.2.price possible certain

def markedPathSum (possible certain : ℕ)
    (paths : List (List MarkedScanNode × MarkedScanState)) : MarkedScanMass :=
  ⟨(paths.map fun path => (markedPathPrice possible certain path).positive).sum,
    (paths.map fun path => (markedPathPrice possible certain path).negative).sum,
    (paths.map fun path => (markedPathPrice possible certain path).absolute).sum⟩

private theorem markedPathSum_prepend (possible certain : ℕ) (node : MarkedScanNode)
    (paths : List (List MarkedScanNode × MarkedScanState)) :
    markedPathSum possible certain (paths.map fun path => (node :: path.1, path.2)) =
      markedPathSum possible certain paths := by
  simp only [markedPathSum, List.map_map, Function.comp_def, markedPathPrice]

private theorem markedPathSum_append (possible certain : ℕ)
    (left right : List (List MarkedScanNode × MarkedScanState)) :
    markedPathSum possible certain (left ++ right) =
      (markedPathSum possible certain left).add (markedPathSum possible certain right) := by
  simp only [markedPathSum, MarkedScanMass.add, List.map_append, List.sum_append]

theorem markedScan_eq_pathSum (possible certain : ℕ) (nodes : List MarkedScanNode)
    (state : MarkedScanState) :
    markedScan possible certain nodes state =
      markedPathSum possible certain (markedAdmittedPaths possible certain nodes state) := by
  induction nodes generalizing state with
  | nil =>
    cases priced : state.price possible certain
    simp [markedScan, markedAdmittedPaths, markedPathSum, markedPathPrice, priced]
  | cons node rest ih =>
    by_cases passes : markedCanDescend possible certain (state.take node)
    · have checked : (state.take node).gateLower.headD 0 < 3812500000 ∧
          (state.take node).gateLower.headD 0 ≤ max possible certain := passes
      rw [markedScan, markedAdmittedPaths, ite_eq_left checked, ite_eq_left checked,
        ih, ih, markedPathSum_append, markedPathSum_prepend]
    · have failed : ¬ ((state.take node).gateLower.headD 0 < 3812500000 ∧
          (state.take node).gateLower.headD 0 ≤ max possible certain) := passes
      rw [markedScan, markedAdmittedPaths, ite_eq_right failed, ite_eq_right failed, List.append_nil]
      exact ih state

theorem markedAdmittedPaths_sublist (possible certain : ℕ) {nodes : List MarkedScanNode}
    {state : MarkedScanState} {path : List MarkedScanNode × MarkedScanState}
    (member : path ∈ markedAdmittedPaths possible certain nodes state) :
    path.1.Sublist nodes := by
  induction nodes generalizing state path with
  | nil =>
    have same : path = ([], state) := by simpa [markedAdmittedPaths] using member
    simp [same]
  | cons node rest ih =>
    simp only [markedAdmittedPaths, List.mem_append] at member
    rcases member with skipped | chosen
    · exact List.Sublist.cons _ (ih skipped)
    · split_ifs at chosen with passes
      · obtain ⟨tail, inside, rfl⟩ := List.mem_map.mp chosen
        exact List.Sublist.cons_cons _ (ih inside)
      · simp at chosen

def markedFoldNodes (word : List MarkedScanNode) (state : MarkedScanState) : MarkedScanState :=
  word.foldl MarkedScanState.take state

def markedCanKeepPrefix (possible certain : ℕ) (word : List MarkedScanNode)
    (state : MarkedScanState) : Prop :=
  markedCanDescend possible certain (markedFoldNodes word state)

def markedAllPaths : List MarkedScanNode → MarkedScanState →
    List (List MarkedScanNode × MarkedScanState)
  | [], state => [([], state)]
  | node :: rest, state =>
    markedAllPaths rest state ++
      (markedAllPaths rest (state.take node)).map fun path => (node :: path.1, path.2)

theorem markedAllPaths_sublist {nodes : List MarkedScanNode} {state : MarkedScanState}
    {path : List MarkedScanNode × MarkedScanState}
    (member : path ∈ markedAllPaths nodes state) :
    path.1.Sublist nodes := by
  induction nodes generalizing state path with
  | nil =>
    have same : path = ([], state) := by simpa [markedAllPaths] using member
    simp [same]
  | cons node rest ih =>
    simp only [markedAllPaths, List.mem_append, List.mem_map] at member
    rcases member with skipped | ⟨tail, inside, rfl⟩
    · exact List.Sublist.cons _ (ih skipped)
    · exact List.Sublist.cons_cons _ (ih inside)

private theorem filter_markedPath_prepend (node : MarkedScanNode)
    (accepts : List MarkedScanNode → Bool) (paths : List (List MarkedScanNode × MarkedScanState)) :
    ((paths.map fun path => (node :: path.1, path.2)).filter fun path => accepts path.1) =
      (paths.filter fun path => accepts (node :: path.1)).map fun path => (node :: path.1, path.2) := by
  induction paths with
  | nil => rfl
  | cons path rest ih =>
    cases checked : accepts (node :: path.1) <;> simp [checked, ih]

/-- A witness that each physically accepted word satisfies the numerical
prefix tests is enough to remove all pruning from the physical sum. -/
theorem markedAdmittedPaths_filter_eq_all (possible certain : ℕ) (nodes : List MarkedScanNode)
    (state : MarkedScanState) (accepts : List MarkedScanNode → Bool)
    (safe : ∀ word, word.Sublist nodes → accepts word = true →
      ∀ before node after, word = before ++ node :: after →
        markedCanKeepPrefix possible certain (before ++ [node]) state) :
    ((markedAdmittedPaths possible certain nodes state).filter fun path => accepts path.1) =
      (markedAllPaths nodes state).filter fun path => accepts path.1 := by
  induction nodes generalizing state accepts with
  | nil => rfl
  | cons node tail ih =>
    have safeSkip : ∀ word, word.Sublist tail → accepts word = true →
        ∀ before next after, word = before ++ next :: after →
          markedCanKeepPrefix possible certain (before ++ [next]) state := by
      intro word subset passed before next after split
      exact safe word (List.Sublist.cons _ subset) passed before next after split
    have safeTake : ∀ word, word.Sublist tail → accepts (node :: word) = true →
        ∀ before next after, word = before ++ next :: after →
          markedCanKeepPrefix possible certain (before ++ [next]) (state.take node) := by
      intro word subset passed before next after split
      exact safe (node :: word) (List.Sublist.cons_cons _ subset) passed (node :: before) next after
        (congrArg (node :: ·) split)
    simp only [markedAdmittedPaths, markedAllPaths, List.filter_append, ih state accepts safeSkip]
    congr 1
    by_cases checked : markedCanDescend possible certain (state.take node)
    · have passes : (state.take node).gateLower.headD 0 < 3812500000 ∧
          (state.take node).gateLower.headD 0 ≤ max possible certain := checked
      rw [ite_eq_left passes, filter_markedPath_prepend, filter_markedPath_prepend,
        ih (state.take node) (fun word => accepts (node :: word)) safeTake]
    · have fails : ¬ ((state.take node).gateLower.headD 0 < 3812500000 ∧
          (state.take node).gateLower.headD 0 ≤ max possible certain) := checked
      rw [ite_eq_right fails, List.filter_nil, filter_markedPath_prepend]
      have invalid : ∀ path ∈ markedAllPaths tail (state.take node),
          accepts (node :: path.1) = false := by
        intro path member
        apply Bool.eq_false_of_not_eq_true
        intro accepted
        have valid : markedCanDescend possible certain (state.take node) :=
          safe (node :: path.1) (List.Sublist.cons_cons _ (markedAllPaths_sublist member))
            accepted [] node path.1 rfl
        exact checked valid
      rw [List.filter_eq_nil_iff.mpr (fun path member => by simp [invalid path member])]
      rfl

theorem markedAdmittedPaths_state_eq (possible certain : ℕ) {nodes : List MarkedScanNode}
    {state : MarkedScanState} {path : List MarkedScanNode × MarkedScanState}
    (member : path ∈ markedAdmittedPaths possible certain nodes state) :
    path.2 = markedFoldNodes path.1 state := by
  induction nodes generalizing state path with
  | nil =>
    have same : path = ([], state) := by simpa [markedAdmittedPaths] using member
    simp [same, markedFoldNodes]
  | cons node rest ih =>
    simp only [markedAdmittedPaths, List.mem_append] at member
    rcases member with skipped | chosen
    · exact ih skipped
    · split_ifs at chosen
      · obtain ⟨tail, inside, rfl⟩ := List.mem_map.mp chosen
        exact ih (state := state.take node) (path := tail) inside
      · simp at chosen

def markedGateVector (roundUp : Bool) (state : MarkedScanState) : List ℕ :=
  if roundUp then state.gateUpper else state.gateLower

def markedPrecedingTotal (roundUp : Bool) (state : MarkedScanState) : ℕ :=
  if roundUp then state.totalUpper else state.totalLower

private def markedWholeSlab (roundUp : Bool) : ℕ := if roundUp then 15 else 0

private def markedStepTick (denominator : ℕ) (roundUp : Bool) (item : RootCorner) (slab : ℕ) : ℕ :=
  if roundUp then markedSlabUpper denominator item (slab + 1) else markedSlabLower denominator item slab

private theorem head_slab_vector (values : ℕ → ℕ) :
    ((List.range 16).map values).headD 0 = values 0 := rfl

private theorem last_slab_vector (values : ℕ → ℕ) :
    ((List.range 16).map values).getLastD 0 = values 15 := rfl

private theorem markedTake_vector (denominator : ℕ) (roundUp : Bool) (item : RootCorner)
    (state : MarkedScanState) (vector : ℕ → ℕ)
    (aligned : markedGateVector roundUp state = (List.range 16).map vector) :
    markedGateVector roundUp (state.take (markedScanNodeFor denominator item)) =
      (List.range 16).map fun slab => if state.depth % 2 = 0 then
        max (vector (markedWholeSlab roundUp))
          (markedPrecedingTotal roundUp state + 3 * markedStepTick denominator roundUp item slab)
        else vector slab := by
  cases roundUp <;> by_cases tested : state.depth % 2 = 0 <;>
    simp [markedGateVector] at aligned <;>
    simp [markedGateVector, markedScanNodeFor, MarkedScanState.take, aligned, tested,
      markedWholeSlab, markedPrecedingTotal, markedStepTick, List.map_map, Function.comp_def] <;>
    intros <;> rfl

private theorem markedTake_preceding (denominator : ℕ) (roundUp : Bool) (item : RootCorner)
    (state : MarkedScanState) :
    markedPrecedingTotal roundUp (state.take (markedScanNodeFor denominator item)) =
      markedPrecedingTotal roundUp state +
        markedStepTick denominator roundUp item (markedWholeSlab roundUp) := by
  cases roundUp <;> rfl

/-- The numeric 16-vector update is the scalar outward Rosser recursion in
every slab, including the full endpoint carried to later tests. -/
theorem markedFoldWord_gateVector (denominator : ℕ) (roundUp : Bool) (word : List RootCorner) :
    ∀ (state : MarkedScanState) (vector : ℕ → ℕ),
      markedGateVector roundUp state = (List.range 16).map vector →
      markedGateVector roundUp (markedFoldNodes (word.map (markedScanNodeFor denominator)) state) =
        (List.range 16).map fun slab => markedSupportGate denominator true roundUp slab word
          state.depth (markedPrecedingTotal roundUp state) (vector (markedWholeSlab roundUp)) (vector slab) := by
  induction word with
  | nil => intro state vector aligned; exact aligned
  | cons item rest ih =>
    intro state vector aligned
    let selected := state.take (markedScanNodeFor denominator item)
    let updated := fun slab => if state.depth % 2 = 0 then
      max (vector (markedWholeSlab roundUp))
        (markedPrecedingTotal roundUp state + 3 * markedStepTick denominator roundUp item slab)
      else vector slab
    have newVector : markedGateVector roundUp selected = (List.range 16).map updated :=
      markedTake_vector denominator roundUp item state vector aligned
    change markedGateVector roundUp
        (markedFoldNodes (rest.map (markedScanNodeFor denominator)) selected) = _
    rw [ih selected updated newVector]
    have selectedDepth : selected.depth = state.depth + 1 := rfl
    have selectedTotal : markedPrecedingTotal roundUp selected =
        markedPrecedingTotal roundUp state +
          markedStepTick denominator roundUp item (markedWholeSlab roundUp) :=
      markedTake_preceding denominator roundUp item state
    have parity : (state.depth + 1) % 2 = 1 ↔ state.depth % 2 = 0 := by omega
    simp only [markedSupportGate, selectedDepth, selectedTotal, updated]
    cases roundUp <;>
      simp [markedStepTick, markedWholeSlab, parity]

def markedNodeDenominator (nodes : List MarkedScanNode) : ℕ :=
  (nodes.map fun node => node.prime - 1).prod

def markedNodeConductorNumerator (nodes : List MarkedScanNode) : ℕ :=
  (nodes.map fun node => node.prime - 3).prod

theorem markedAdmittedPaths_exact_weights (possible certain : ℕ) {nodes : List MarkedScanNode}
    (primeLarge : ∀ node ∈ nodes, 1 < node.prime)
    {state : MarkedScanState} {omitted priorConductor : ℕ}
    (principal : state.principal = markedNodeDenominator nodes * omitted)
    (absolute : state.absolute = markedNodeDenominator nodes * omitted * priorConductor)
    {path : List MarkedScanNode × MarkedScanState}
    (member : path ∈ markedAdmittedPaths possible certain nodes state) :
    path.2.depth = state.depth + path.1.length ∧
      path.2.principal * markedNodeDenominator path.1 = state.principal ∧
      path.2.absolute * markedNodeDenominator path.1 =
        state.absolute * markedNodeConductorNumerator path.1 := by
  induction nodes generalizing state omitted priorConductor path with
  | nil =>
    have same : path = ([], state) := by simpa [markedAdmittedPaths] using member
    simp [same, markedNodeDenominator, markedNodeConductorNumerator]
  | cons node rest ih =>
    have large := primeLarge node (by simp)
    have tailLarge : ∀ item ∈ rest, 1 < item.prime :=
      fun item inside => primeLarge item (List.mem_cons_of_mem _ inside)
    have primeFactor : 0 < node.prime - 1 := Nat.sub_pos_of_lt large
    have factors : markedNodeDenominator (node :: rest) =
        (node.prime - 1) * markedNodeDenominator rest := rfl
    simp only [markedAdmittedPaths, List.mem_append] at member
    rcases member with skipped | chosen
    · apply ih tailLarge (omitted := (node.prime - 1) * omitted) (priorConductor := priorConductor)
      · rw [principal, factors]
        ac_rfl
      · rw [absolute, factors]
        ac_rfl
      · exact skipped
    · split_ifs at chosen with passes
      · obtain ⟨tail, inside, rfl⟩ := List.mem_map.mp chosen
        have dividesPrincipal : (state.take node).principal = markedNodeDenominator rest * omitted := by
          change state.principal / (node.prime - 1) = _
          rw [principal, factors, Nat.mul_assoc, Nat.mul_div_cancel_left _ primeFactor]
        have dividesAbsolute : (state.take node).absolute =
            markedNodeDenominator rest * omitted * (priorConductor * (node.prime - 3)) := by
          change state.absolute / (node.prime - 1) * (node.prime - 3) = _
          rw [absolute, factors, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_div_cancel_left _ primeFactor]
          ac_rfl
        obtain ⟨tailDepth, tailPrincipal, tailAbsolute⟩ :=
          ih tailLarge dividesPrincipal dividesAbsolute inside
        refine ⟨?_, ?_, ?_⟩
        · change tail.2.depth = state.depth + (tail.1.length + 1)
          rw [tailDepth]
          change state.depth + 1 + tail.1.length = _
          omega
        · change tail.2.principal *
              ((node.prime - 1) * markedNodeDenominator tail.1) = state.principal
          rw [principal, factors]
          calc
            _ = (node.prime - 1) * (tail.2.principal * markedNodeDenominator tail.1) := by ac_rfl
            _ = _ := by rw [tailPrincipal, dividesPrincipal, Nat.mul_assoc]
        · change tail.2.absolute * ((node.prime - 1) * markedNodeDenominator tail.1) =
              state.absolute * ((node.prime - 3) * markedNodeConductorNumerator tail.1)
          rw [absolute, factors]
          calc
            _ = (node.prime - 1) * (tail.2.absolute * markedNodeDenominator tail.1) := by ac_rfl
            _ = _ := by rw [tailAbsolute, dividesAbsolute]; ac_rfl
      · simp at chosen

def markedGateSample (cap possible certain : ℕ) : MarkedScanMass :=
  let primes := rootPrimes cap
  let common := rootPrimeProduct primes
  let corners := List.replicate 16 0
  markedScan possible certain (markedScanNodes primes) ⟨0, 0, 0, corners, corners, common, common⟩

def markedSamplePaths (cap possible certain : ℕ) :
    List (List MarkedScanNode × MarkedScanState) :=
  let primes := rootPrimes cap
  let common := rootPrimeProduct primes
  let corners := List.replicate 16 0
  markedAdmittedPaths possible certain (markedScanNodes primes) ⟨0, 0, 0, corners, corners, common, common⟩

theorem markedGateSample_eq_pathSum (cap possible certain : ℕ) :
    markedGateSample cap possible certain =
      markedPathSum possible certain (markedSamplePaths cap possible certain) :=
  markedScan_eq_pathSum _ _ _ _

private def markedScanLog (possible : ℕ) (tick : ℕ → ℕ) :
    List MarkedScanNode → MarkedScanState → ℕ → ℕ
  | [], state, logarithms => (state.price possible 0).absolute * logarithms
  | node :: rest, state, logarithms =>
    let skip := markedScanLog possible tick rest state logarithms
    let take := state.take node
    if take.gateLower.headD 0 < 3812500000 ∧ take.gateLower.headD 0 ≤ possible then
      skip + markedScanLog possible tick rest take (logarithms + tick node.prime)
    else skip

def markedGateLogMoment (cap possible : ℕ) (tick : ℕ → ℕ) : ℕ :=
  let primes := rootPrimes cap
  let common := rootPrimeProduct primes
  let corners := List.replicate 16 0
  markedScanLog possible tick (markedScanNodes primes) ⟨0, 0, 0, corners, corners, common, common⟩ 0

def markedPathLogTicks (tick : ℕ → ℕ) (path : List MarkedScanNode × MarkedScanState) : ℕ :=
  (path.1.map fun node => tick node.prime).sum

private theorem markedScanLog_eq_sum (possible certain : ℕ) (ordered : certain ≤ possible)
    (tick : ℕ → ℕ) (nodes : List MarkedScanNode) (state : MarkedScanState) (prior : ℕ) :
    markedScanLog possible tick nodes state prior =
      ((markedAdmittedPaths possible certain nodes state).map fun path =>
        (markedPathPrice possible certain path).absolute * (prior + markedPathLogTicks tick path)).sum := by
  induction nodes generalizing state prior with
  | nil =>
    simp only [markedScanLog, markedAdmittedPaths, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, markedPathLogTicks, Nat.add_zero, markedPathPrice]
    rfl
  | cons node rest ih =>
    simp only [markedScanLog, markedAdmittedPaths, max_eq_left ordered]
    split
    · rw [List.map_append, List.sum_append, ih state prior, ih (state.take node) (prior + tick node.prime)]
      simp only [List.map_map, Function.comp_def, markedPathPrice, markedPathLogTicks, List.map_cons,
        List.sum_cons, Nat.add_assoc]
    · simpa only [List.append_nil] using ih state prior

theorem markedGateLogMoment_eq_pathSum (cap possible certain : ℕ) (ordered : certain ≤ possible)
    (tick : ℕ → ℕ) :
    markedGateLogMoment cap possible tick =
      ((markedSamplePaths cap possible certain).map fun path =>
        (markedPathPrice possible certain path).absolute * markedPathLogTicks tick path).sum := by
  unfold markedGateLogMoment markedSamplePaths
  simpa only [Nat.zero_add] using markedScanLog_eq_sum possible certain ordered tick
    (markedScanNodes (rootPrimes cap))
    ⟨0, 0, 0, List.replicate 16 0, List.replicate 16 0, rootPrimeProduct (rootPrimes cap),
      rootPrimeProduct (rootPrimes cap)⟩ 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateAtUpperLevel73 :
    markedGateSample 73 3812500000 3812500000 =
      ⟨2006811975305691152311910400, 1089694510181898931666944000, 1661320041020679810035220480000⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes73]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedGateAtPointThree79 :
    markedGateSample 79 3000000000 3000000000 =
      ⟨157259972639307748416159744000, 83837267696480305247944704000, 23227149430822644236954684620800⟩ := by
  unfold markedGateSample
  rw [pilotRootPrimes79]
  decide +kernel

#print axioms pilotMarkedGateAtUpperLevel73
#print axioms pilotMarkedGateAtPointThree79
#print axioms markedGateSample_eq_pathSum
#print axioms markedAdmittedPaths_exact_weights
#print axioms markedFoldWord_gateVector
#print axioms markedAdmittedPaths_filter_eq_all
#print axioms markedGateLogMoment_eq_pathSum

end UnifiedSievePilot
