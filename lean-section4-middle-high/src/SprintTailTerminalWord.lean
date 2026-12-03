import SprintTailTerminalPhysical
import SprintTailDistributionBlockSum

namespace UnifiedSievePilot

open Finset
open ChenSections.LowerSwitchedProofCharacters (modulus)
open scoped Classical

noncomputable section

/-- The exterior mark belongs to the mandatory list of the primitive block.
The root uses mark 1 and contributes no extra prime coordinate. -/
def sprintTailTerminalFixedPrimes (mark : ℕ) (word : List ℕ) : Finset ℕ :=
  if mark = 1 then word.toFinset else insert mark word.toFinset

theorem sprintTailTerminal_fixedModulus {mark : ℕ} {word : List ℕ}
    (distinct : word.Nodup) (markOutside : mark ∉ word) :
    modulus (sprintTailTerminalFixedPrimes mark word) = mark * word.prod := by
  unfold sprintTailTerminalFixedPrimes modulus
  by_cases root : mark = 1
  · rw [if_pos root, List.prod_toFinset _ distinct, root, one_mul] <;> simp
  · rw [if_neg root, prod_insert (fun present => markOutside (List.mem_toFinset.mp present)),
      List.prod_toFinset _ distinct] <;> simp

private theorem tailWordSign_child (word : List ℕ) (child : ℕ) :
    ordinaryWordSign (word ++ [child]) = -ordinaryWordSign word := by
  unfold ordinaryWordSign
  simp only [List.length_append, List.length_cons, List.length_nil, zero_add]
  split <;> split <;> norm_num at * <;> omega

/-- The exact signed terminal sum is one AP block, with an overall parity
sign from the mandatory word. -/
theorem sprintTailTerminal_blockValue_eq_AP (N mark : ℕ) (bases : Finset ℕ)
    (word children : List ℕ) (wordDistinct : word.Nodup) (childrenDistinct : children.Nodup)
    (markOutside : mark ∉ word)
    (childOutside : ∀ p ∈ children, p ∉ sprintTailTerminalFixedPrimes mark word) :
    tailRosserBlockValue (fun w => ordinaryWordSign w * ordinaryHeadAPError N (mark * w.prod) bases)
        (word, children) =
      ordinaryWordSign word * sprintTailTerminalAPError N bases (sprintTailTerminalFixedPrimes mark word)
        children.toFinset := by
  let fixed := sprintTailTerminalFixedPrimes mark word
  let cost (p : ℕ) := ordinaryHeadAPError N (modulus (insert p fixed)) bases
  have equivalent (p : ℕ) (member : p ∈ children) :
      mark * (word ++ [p]).prod = modulus (insert p fixed) := by
    unfold modulus
    rw [prod_insert (childOutside p member)]
    change _ = p * modulus fixed
    rw [sprintTailTerminal_fixedModulus wordDistinct markOutside]
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    ring
  have last : ((children.map fun p => ordinaryWordSign (word ++ [p]) *
      ordinaryHeadAPError N (mark * (word ++ [p]).prod) bases).sum) =
      ∑ p ∈ children.toFinset, (-ordinaryWordSign word) * cost p := by
    rw [List.sum_toFinset _ childrenDistinct]
    congr 1
    exact List.map_congr_left (fun p hp => by
      rw [tailWordSign_child, equivalent p hp])
  unfold tailRosserBlockValue sprintTailTerminalAPError
  change ordinaryWordSign word * ordinaryHeadAPError N (mark * word.prod) bases + _ =
    ordinaryWordSign word * (ordinaryHeadAPError N (modulus fixed) bases - ∑ p ∈ children.toFinset, cost p)
  rw [last, ← mul_sum, sprintTailTerminal_fixedModulus wordDistinct markOutside]
  ring

#print axioms sprintTailTerminal_blockValue_eq_AP

end

end UnifiedSievePilot
