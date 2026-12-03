import PilotMarkedGateSound

namespace UnifiedSievePilot

private def isMarkedPosition (upper : Bool) (depth : ℕ) : Bool :=
  ((depth + 1) % 2 == 1) == upper

private def hasMarkedPosition (upper : Bool) : List RootCorner → ℕ → Bool
  | [], _ => false
  | _ :: tail, depth => isMarkedPosition upper depth || hasMarkedPosition upper tail (depth + 1)

private def roundedLabel (denominator : ℕ) (roundUp : Bool) (stratum : ℕ) (item : RootCorner) : ℕ :=
  if roundUp then markedSlabUpper denominator item (stratum + 1)
  else markedSlabLower denominator item stratum

private def roundedFullLabel (denominator : ℕ) (roundUp : Bool) (item : RootCorner) : ℕ :=
  if roundUp then markedSlabUpper denominator item 16 else markedSlabLower denominator item 0

/-- On a selected Rosser word, stratify the last tested label and keep
the other coordinates at their full outward endpoints. -/
def markedGateAtLastTest (denominator : ℕ) (upper roundUp : Bool) (stratum : ℕ) :
    List RootCorner → ℕ → ℕ → ℕ → ℕ
  | [], _, _, prior => prior
  | item :: tail, depth, total, prior =>
    let full := roundedFullLabel denominator roundUp item
    let chosen := if hasMarkedPosition upper tail (depth + 1) then full
      else roundedLabel denominator roundUp stratum item
    let gate := if isMarkedPosition upper depth then max prior (total + 3 * chosen) else prior
    markedGateAtLastTest denominator upper roundUp stratum tail (depth + 1) (total + full) gate

private theorem markedGateAtLastTest_no_tests (denominator : ℕ) (upper roundUp : Bool) (stratum : ℕ)
    (word : List RootCorner) :
    ∀ depth total gate, hasMarkedPosition upper word depth = false →
      markedGateAtLastTest denominator upper roundUp stratum word depth total gate = gate := by
  induction word with
  | nil => intros; rfl
  | cons item tail ih =>
    intro depth total gate noTests
    have both : isMarkedPosition upper depth = false ∧
        hasMarkedPosition upper tail (depth + 1) = false := by
      simpa only [hasMarkedPosition, Bool.or_eq_false_iff] using noTests
    simpa [markedGateAtLastTest, both.1] using
      ih (depth + 1) (total + roundedFullLabel denominator roundUp item) gate both.2

/-- The running maximum used by the integer scan remembers the last
tested slab even when the word ends at an untested position. -/
theorem markedSupportGate_eq_lastTest (denominator : ℕ) (upper roundUp : Bool) (stratum : ℕ)
    (word : List RootCorner) :
    ∀ depth total full earlier,
      markedSupportGate denominator upper roundUp stratum word depth total full earlier =
        if hasMarkedPosition upper word depth then
          markedGateAtLastTest denominator upper roundUp stratum word depth total full
        else earlier := by
  induction word with
  | nil => intro depth total full earlier; simp [markedSupportGate, hasMarkedPosition]
  | cons item tail ih =>
    intro depth total full earlier
    cases tailTest : hasMarkedPosition upper tail (depth + 1)
    · have noTail := markedGateAtLastTest_no_tests denominator upper roundUp stratum tail
      cases headTest : isMarkedPosition upper depth <;>
        dsimp [isMarkedPosition] at headTest <;>
        simp [hasMarkedPosition, markedSupportGate, ih, markedGateAtLastTest, noTail,
          roundedLabel, roundedFullLabel, tailTest, headTest, isMarkedPosition]
    · cases headTest : isMarkedPosition upper depth <;>
        dsimp [isMarkedPosition] at headTest <;>
        simp [hasMarkedPosition, markedSupportGate, ih, markedGateAtLastTest,
          roundedLabel, roundedFullLabel, tailTest, headTest, isMarkedPosition]

def markedLastTestPrime (upper : Bool) : List RootCorner → ℕ → Option ℕ
  | [], _ => none
  | item :: tail, depth =>
    match markedLastTestPrime upper tail (depth + 1) with
    | some prime => some prime
    | none => if isMarkedPosition upper depth then some item.prime else none

private theorem markedLastTestPrime_isSome (upper : Bool) (word : List RootCorner) :
    ∀ depth, (markedLastTestPrime upper word depth).isSome = hasMarkedPosition upper word depth := by
  induction word with
  | nil => intros; rfl
  | cons item tail ih =>
    intro depth
    cases option : markedLastTestPrime upper tail (depth + 1) <;>
      have tailTest := ih (depth + 1) <;>
      rw [option] at tailTest <;>
      cases headTest : isMarkedPosition upper depth <;>
      simp [markedLastTestPrime, option, hasMarkedPosition, headTest, ← tailTest]

private theorem markedLastTestPrime_member (upper : Bool) {word : List RootCorner}
    {depth prime : ℕ} (located : markedLastTestPrime upper word depth = some prime) :
    prime ∈ word.map RootCorner.prime := by
  induction word generalizing depth with
  | nil => simp [markedLastTestPrime] at located
  | cons item tail ih =>
    cases option : markedLastTestPrime upper tail (depth + 1)
    · by_cases checked : isMarkedPosition upper depth = true
      · have equal : item.prime = prime := by
          simpa [markedLastTestPrime, option, checked] using located
        simp [← equal]
      · simp [markedLastTestPrime, option, checked] at located
    · rename_i tailPrime
      have equal : tailPrime = prime := by simpa [markedLastTestPrime, option] using located
      exact List.mem_cons_of_mem _ (ih (option.trans (congrArg some equal)))

def markedTestFunction (upper : Bool) (position : ℕ) : Bool :=
  (position % 2 == 1) == upper

private theorem integerMarkedGate_no_tests (upper : Bool) (integerLabel : ℕ → ℕ)
    (word : List RootCorner) :
    ∀ depth total prior, hasMarkedPosition upper word depth = false →
      integerMarkedGate (markedTestFunction upper) integerLabel (depth + 1) total prior
        (word.map RootCorner.prime) = prior := by
  induction word with
  | nil => intro; simp [integerMarkedGate]
  | cons item tail ih =>
    intro depth total prior noTests
    have both : isMarkedPosition upper depth = false ∧
        hasMarkedPosition upper tail (depth + 1) = false := by
      simpa only [hasMarkedPosition, Bool.or_eq_false_iff] using noTests
    have head : markedTestFunction upper (depth + 1) = false := both.1
    simpa [List.map_cons, integerMarkedGate, head] using
      ih (depth + 1) (total + integerLabel item.prime) prior both.2

/-- The integer branch gate is the ordinary forward test with only the
last tested prime assigned its slab endpoint. -/
theorem markedGateAtLastTest_eq_integer (denominator : ℕ) (upper roundUp : Bool) (stratum : ℕ)
    (word : List RootCorner) (distinct : (word.map RootCorner.prime).Nodup)
    (integerLabel : ℕ → ℕ) :
    ∀ depth total prior,
      (∀ item ∈ word, integerLabel item.prime =
        if markedLastTestPrime upper word depth = some item.prime
        then roundedLabel denominator roundUp stratum item
        else roundedFullLabel denominator roundUp item) →
      markedGateAtLastTest denominator upper roundUp stratum word depth total prior =
        integerMarkedGate (markedTestFunction upper) integerLabel (depth + 1) total prior
          (word.map RootCorner.prime) := by
  induction word with
  | nil => intros; rfl
  | cons item tail ih =>
    intro depth total prior ticks
    have distinctHere := List.nodup_cons.mp distinct
    have state := markedLastTestPrime_isSome upper tail (depth + 1)
    cases tailAxis : markedLastTestPrime upper tail (depth + 1)
    · have tailEmpty : hasMarkedPosition upper tail (depth + 1) = false := by
        simpa [tailAxis] using state.symm
      have markedTail := markedGateAtLastTest_no_tests denominator upper roundUp stratum tail
      have integerTail := integerMarkedGate_no_tests upper integerLabel tail
      cases tested : isMarkedPosition upper depth
      · have head : markedTestFunction upper (depth + 1) = false := tested
        simp [markedGateAtLastTest, tested, markedTail, tailEmpty,
          integerMarkedGate, head, integerTail]
      · have head : markedTestFunction upper (depth + 1) = true := tested
        have exactHead : integerLabel item.prime = roundedLabel denominator roundUp stratum item := by
          simpa [markedLastTestPrime, tailAxis, tested] using ticks item (by simp)
        simp [markedGateAtLastTest, tested, markedTail, tailEmpty,
          integerMarkedGate, head, integerTail, exactHead]
    · rename_i prime
      have tailMarked : hasMarkedPosition upper tail (depth + 1) = true := by
        simpa [tailAxis] using state.symm
      have primeMember := markedLastTestPrime_member upper tailAxis
      have primeNotHead : prime ≠ item.prime := fun equal => distinctHere.1 (equal ▸ primeMember)
      have exactHead : integerLabel item.prime = roundedFullLabel denominator roundUp item := by
        simpa [markedLastTestPrime, tailAxis, primeNotHead] using ticks item (by simp)
      have tailTicks : ∀ p ∈ tail, integerLabel p.prime =
          if markedLastTestPrime upper tail (depth + 1) = some p.prime
          then roundedLabel denominator roundUp stratum p else roundedFullLabel denominator roundUp p := by
        intro p member
        simpa [markedLastTestPrime, tailAxis] using ticks p (List.mem_cons_of_mem _ member)
      cases tested : isMarkedPosition upper depth
      · have head : markedTestFunction upper (depth + 1) = false := tested
        simp [markedGateAtLastTest, tested, tailMarked, integerMarkedGate, head, exactHead,
          ih distinctHere.2 _ _ _ tailTicks]
      · have head : markedTestFunction upper (depth + 1) = true := tested
        simp [markedGateAtLastTest, tested, tailMarked, integerMarkedGate, head, exactHead,
          ih distinctHere.2 _ _ _ tailTicks]

/-- The first lower slab uses the same downward endpoint at every label.
This is the full-corner gate used to decide whether to keep a prefix. -/
theorem markedSupportGate_lower_zero_eq_integer (denominator : ℕ) (upper : Bool)
    (word : List RootCorner) (distinct : (word.map RootCorner.prime).Nodup)
    (integerLabel : ℕ → ℕ)
    (aligned : ∀ item ∈ word, integerLabel item.prime = markedSlabLower denominator item 0) :
    markedSupportGate denominator upper false 0 word 0 0 0 0 =
      integerMarkedGate (markedTestFunction upper) integerLabel 1 0 0 (word.map RootCorner.prime) := by
  rw [markedSupportGate_eq_lastTest]
  cases tests : hasMarkedPosition upper word 0
  · have untested := integerMarkedGate_no_tests upper integerLabel word 0 0 0 tests
    simpa [tests] using untested.symm
  · simp only [tests, ite_true]
    apply markedGateAtLastTest_eq_integer _ _ _ _ _ distinct _ 0 0 0
    intro item member
    simp [roundedLabel, roundedFullLabel, aligned item member]

def markedSlabStep (axis : Option ℕ) (sampleUpper : Bool) (stratum prime : ℕ) : ℕ :=
  if axis = some prime then
    if sampleUpper then stratum + 1 else stratum
  else if sampleUpper then 16 else 0

theorem markedSupportGate_eq_integer_slab (denominator : ℕ) (upper roundUp : Bool)
    (stratum : ℕ) (word : List RootCorner) (distinct : (word.map RootCorner.prime).Nodup)
    (integerLabel : ℕ → ℕ)
    (aligned : ∀ item ∈ word, integerLabel item.prime =
      let step := markedSlabStep (markedLastTestPrime upper word 0) roundUp stratum item.prime
      if roundUp then markedSlabUpper denominator item step else markedSlabLower denominator item step) :
    markedSupportGate denominator upper roundUp stratum word 0 0 0 0 =
      integerMarkedGate (markedTestFunction upper) integerLabel 1 0 0 (word.map RootCorner.prime) := by
  rw [markedSupportGate_eq_lastTest]
  cases tests : hasMarkedPosition upper word 0
  · have untested := integerMarkedGate_no_tests upper integerLabel word 0 0 0 tests
    simpa [tests] using untested.symm
  · simp only [tests, ite_true]
    apply markedGateAtLastTest_eq_integer _ _ _ _ _ distinct _ 0 0 0
    intro item member
    rw [aligned item member]
    cases roundUp <;>
      by_cases chosen : markedLastTestPrime upper word 0 = some item.prime <;>
      simp [markedSlabStep, roundedLabel, roundedFullLabel, chosen]

theorem markedLastTestPrime_mem (upper : Bool) {word : List RootCorner} {position prime : ℕ}
    (chosen : markedLastTestPrime upper word position = some prime) :
    prime ∈ word.map RootCorner.prime :=
  markedLastTestPrime_member upper chosen

theorem markedLastTestPrime_upper_none {word : List RootCorner}
    (choice : markedLastTestPrime true word 0 = none) : word = [] := by
  cases word with
  | nil => rfl
  | cons item rest =>
    have test := markedLastTestPrime_isSome true (item :: rest) 0
    simp [choice, hasMarkedPosition, isMarkedPosition] at test

#print axioms markedSupportGate_eq_lastTest
#print axioms markedGateAtLastTest_eq_integer
#print axioms markedSupportGate_lower_zero_eq_integer
#print axioms markedSupportGate_eq_integer_slab

end UnifiedSievePilot
