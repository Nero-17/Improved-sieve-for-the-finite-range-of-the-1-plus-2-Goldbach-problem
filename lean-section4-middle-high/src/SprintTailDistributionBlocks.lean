import OrdinaryWordExpansion
import Mathlib.Tactic

namespace UnifiedSievePilot

noncomputable section

/-- Each entry gives the actual selected word ending at a passing tested
letter, together with the smaller primes eligible as its optional child. -/
def tailRosserTerminalBlocks {α : Type*} (passes : List α → α → Bool) :
    Bool → List α → List α → List (List α × List α)
  | _, [], _ => []
  | false, p :: rest, selected =>
      tailRosserTerminalBlocks passes false rest selected ++
        (tailRosserTerminalBlocks passes true rest (p :: selected)).map (fun block => (p :: block.1, block.2))
  | true, p :: rest, selected =>
      tailRosserTerminalBlocks passes true rest selected ++
        if passes selected p then
          ([p], rest) :: (tailRosserTerminalBlocks passes false rest (p :: selected)).map
            (fun block => (p :: block.1, block.2))
        else []

def tailRosserBlockCharge {α : Type*} (density : α → ℝ) (block : List α × List α) : ℝ :=
  signedWordMass density block.1 * (1 - (block.2.map density).sum)

private theorem tailRosserBlockCharge_prepend {α : Type*} (density : α → ℝ) (p : α)
    (blocks : List (List α × List α)) :
    ((blocks.map (fun block => (p :: block.1, block.2))).map (tailRosserBlockCharge density)).sum =
      -density p * (blocks.map (tailRosserBlockCharge density)).sum := by
  induction blocks with
  | nil => simp
  | cons block rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have charge : tailRosserBlockCharge density (p :: block.1, block.2) =
        -density p * tailRosserBlockCharge density block := by
      unfold tailRosserBlockCharge signedWordMass
      simp only [List.map_cons, List.prod_cons]
      ring
    rw [charge, mul_add]

/-- Regroup the actual Rosser polynomial by the last tested letter and its
optional child. This identity applies also to the actual indicator densities,
so the root polynomial can be Fourier transformed after regrouping. -/
theorem tail_rosserMass_eq_terminalBlocks {α : Type*} (density : α → ℝ)
    (passes : List α → α → Bool) (primes selected : List α) :
    (rosserMass density passes primes selected).1 = 1 +
      ((tailRosserTerminalBlocks passes true primes selected).map (tailRosserBlockCharge density)).sum ∧
    (rosserMass density passes primes selected).2 = 1 - (primes.map density).sum +
      ((tailRosserTerminalBlocks passes false primes selected).map (tailRosserBlockCharge density)).sum := by
  induction primes generalizing selected with
  | nil => simp [rosserMass, tailRosserTerminalBlocks]
  | cons p rest ih =>
    obtain ⟨upperSkip, lowerSkip⟩ := ih selected
    obtain ⟨upperTake, lowerTake⟩ := ih (p :: selected)
    cases allowed : passes selected p <;> constructor <;>
      simp only [rosserMass, tailRosserTerminalBlocks, allowed, Bool.false_eq_true, ↓reduceIte,
        List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero, sub_zero,
        List.map_cons, List.sum_cons, tailRosserBlockCharge_prepend,
        upperSkip, lowerSkip, upperTake, lowerTake, tailRosserBlockCharge, signedWordMass,
        List.prod_cons, List.prod_nil, mul_one] <;> ring

end

end UnifiedSievePilot

#print axioms UnifiedSievePilot.tail_rosserMass_eq_terminalBlocks
