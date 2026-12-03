import SprintTailDistributionBlocks
import OrdinaryPhysicalWordSum
import Mathlib.Tactic

namespace UnifiedSievePilot

open Finset

/-- A passing tested word contributes itself and each word obtained by adding
one smaller untested child. The weight may depend on the entire word. -/
def tailRosserBlockValue {α : Type*} (value : List α → ℝ) (block : List α × List α) : ℝ :=
  value block.1 + (block.2.map fun child => value (block.1 ++ [child])).sum

/-- The regrouping is valid for arbitrary accepted-word weights, in particular
for the signed AP remainder whose price is a function of the full modulus. -/
theorem tail_rosserWordSum_eq_terminalBlocks {α : Type*} (passes : List α → α → Bool)
    (primes selected : List α) (value : List α → ℝ) :
    ((rosserAcceptedWords passes true primes selected).map value).sum = value [] +
      ((tailRosserTerminalBlocks passes true primes selected).map (tailRosserBlockValue value)).sum ∧
    ((rosserAcceptedWords passes false primes selected).map value).sum =
      value [] + (primes.map fun p => value [p]).sum +
      ((tailRosserTerminalBlocks passes false primes selected).map (tailRosserBlockValue value)).sum := by
  induction primes generalizing selected value with
  | nil => simp [rosserAcceptedWords, tailRosserTerminalBlocks]
  | cons p rest ih =>
    obtain ⟨upperSkip, lowerSkip⟩ := ih selected value
    obtain ⟨upperTake, lowerTake⟩ := ih (p :: selected) (fun word => value (p :: word))
    have transfer (block : List α × List α) :
        tailRosserBlockValue value (p :: block.1, block.2) =
          tailRosserBlockValue (fun word => value (p :: word)) block := rfl
    have firstBlock : tailRosserBlockValue value ([p], rest) =
        value [p] + (rest.map fun child => value [p, child]).sum := rfl
    cases allowed : passes selected p <;> constructor <;>
      simp only [rosserAcceptedWords, tailRosserTerminalBlocks, allowed, Bool.not_false, Bool.not_true,
        Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte, List.map_append,
        List.map_nil, List.sum_nil, List.sum_append, List.map_map, Function.comp_def,
        List.map_cons, List.sum_cons, transfer, upperSkip, lowerSkip, upperTake, lowerTake,
        firstBlock, add_zero] <;> ring

end UnifiedSievePilot

#print axioms UnifiedSievePilot.tail_rosserWordSum_eq_terminalBlocks
