import OrdinaryHighCenteredColumns

namespace UnifiedSievePilot

open Finset
open scoped Classical

noncomputable section

/-- The two terms of a tested Rosser block share all fixed divisibility
conditions. Only the last optional child appears with the opposite sign. -/
def sprintTailTerminalMultiplier (number input : ℕ) (head fixed children : Finset ℕ) : ℂ :=
  (if ∀ p ∈ head, ¬p ∣ number - input then 1 else 0) *
    (∏ p ∈ fixed, if p ∣ number - input then (1 : ℂ) else 0) *
    (1 - ∑ p ∈ children, if p ∣ number - input then (1 : ℂ) else 0)

def sprintTailTerminalChildConstant (children : Finset ℕ) : ℝ :=
  1 - ∑ p ∈ children, ordinaryPrimeDensity p

def sprintTailTerminalCentered (number input : ℕ) (head selected : Finset ℕ) : ℂ :=
  (if ∀ p ∈ head, ¬p ∣ number - input then 1 else 0) *
    ∏ p ∈ selected, (ordinaryCentered p (p ∣ number - input) : ℂ)

def sprintTailTerminalLinear (fixed children : Finset ℕ) (column : Finset ℕ → ℂ) : ℂ :=
  (∏ p ∈ fixed, (ordinaryPrimeDensity p : ℂ)) *
    ∑ selected ∈ fixed.powerset, (-1 : ℂ)^selected.card *
      ((sprintTailTerminalChildConstant children : ℂ) * column selected +
        ∑ p ∈ children, (ordinaryPrimeDensity p : ℂ) * column (insert p selected))

private theorem terminalAtom_eq_centered (p : ℕ) (prime : p.Prime) (hits : Prop) :
    (if hits then (1 : ℂ) else 0) = (ordinaryPrimeDensity p : ℂ) * (1 - (ordinaryCentered p hits : ℂ)) := by
  have positive : (1 : ℝ) < p := by exact_mod_cast prime.one_lt
  have nonzero : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr positive).ne'
  have exact : (if hits then (1 : ℝ) else 0) = ordinaryPrimeDensity p * (1 - ordinaryCentered p hits) := by
    by_cases hit : hits
    · simp only [if_pos hit, ordinaryCentered, ordinaryPrimeDensity, mul_one, sub_sub_cancel]
      field_simp [nonzero]
    · simp [ordinaryCentered, hit]
  have cast := congrArg Complex.ofReal exact
  by_cases hit : hits <;> simpa only [hit, ite_true, ite_false, Complex.ofReal_one,
    Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_sub] using cast

set_option maxHeartbeats 700000 in
/-- Expand the mandatory indicators and the optional child together before
taking absolute values, so all equal primitive characters keep one phase. -/
theorem sprintTailTerminal_multiplier_eq_centered (number input : ℕ) (head fixed children : Finset ℕ)
    (separate : Disjoint fixed children)
    (prime : ∀ p ∈ fixed ∪ children, p.Prime) :
    sprintTailTerminalMultiplier number input head fixed children =
      sprintTailTerminalLinear fixed children (sprintTailTerminalCentered number input head) := by
  let hit (p : ℕ) := if p ∣ number - input then (1 : ℂ) else 0
  let centered (p : ℕ) := (ordinaryCentered p (p ∣ number - input) : ℂ)
  let density (p : ℕ) := (ordinaryPrimeDensity p : ℂ)
  let survives := if ∀ p ∈ head, ¬p ∣ number - input then (1 : ℂ) else 0
  have every (p : ℕ) (member : p ∈ fixed ∪ children) :
      hit p = density p * (1 - centered p) := by
    have equality := terminalAtom_eq_centered p (prime p member) (p ∣ number - input)
    by_cases yes : p ∣ number - input <;>
      simpa only [hit, density, centered, yes, ite_true, ite_false] using equality
  have required : (∏ p ∈ fixed, hit p) = (∏ p ∈ fixed, density p) *
      ∑ selected ∈ fixed.powerset, (-1 : ℂ)^selected.card * ∏ p ∈ selected, centered p := by
    rw [prod_congr rfl (fun p member => every p (mem_union_left _ member)), prod_mul_distrib]
    congr 1
    simp_rw [sub_eq_add_neg]
    rw [prod_one_add]
    apply sum_congr rfl
    intro selected _
    calc
      _ = ∏ p ∈ selected, (-1 : ℂ) * centered p :=
        prod_congr rfl (fun p _ => (neg_one_mul (centered p)).symm)
      _ = _ := by rw [prod_mul_distrib, prod_const]
  have child : (1 : ℂ) - ∑ p ∈ children, hit p =
      (sprintTailTerminalChildConstant children : ℂ) + ∑ p ∈ children, density p * centered p := by
    rw [sum_congr rfl (fun p member => every p (mem_union_right _ member))]
    simp_rw [mul_sub, mul_one]
    rw [sum_sub_distrib, sprintTailTerminalChildConstant, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum]
    ring
  change survives * (∏ p ∈ fixed, hit p) * (1 - ∑ p ∈ children, hit p) = _
  rw [required, child]
  unfold sprintTailTerminalLinear
  change survives * ((∏ p ∈ fixed, density p) *
    ∑ selected ∈ fixed.powerset, (-1 : ℂ)^selected.card * ∏ p ∈ selected, centered p) *
    ((sprintTailTerminalChildConstant children : ℂ) + ∑ p ∈ children, density p * centered p) = _
  calc
    _ = (∏ p ∈ fixed, density p) *
        ∑ selected ∈ fixed.powerset, (-1 : ℂ)^selected.card *
          (survives * (∏ p ∈ selected, centered p) *
            ((sprintTailTerminalChildConstant children : ℂ) + ∑ p ∈ children, density p * centered p)) := by
      simp_rw [mul_sum, sum_mul]
      apply sum_congr rfl
      intro selected _
      ring
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro selected member
      congr 1
      rw [mul_add, mul_sum]
      unfold sprintTailTerminalCentered
      change survives * (∏ p ∈ selected, centered p) * (sprintTailTerminalChildConstant children : ℂ) +
        (∑ p ∈ children, survives * (∏ q ∈ selected, centered q) * (density p * centered p)) = _
      rw [mul_comm (survives * _) (sprintTailTerminalChildConstant children : ℂ)]
      congr 1
      apply sum_congr rfl
      intro p childMember
      have fresh : p ∉ selected := fun contained =>
        Finset.disjoint_left.mp separate (mem_powerset.mp member contained) childMember
      rw [prod_insert fresh]
      ring

theorem sprintTailTerminal_linear_sum (number : ℕ) (head fixed children inputs : Finset ℕ)
    (weight : ℕ → ℂ) :
    (∑ input ∈ inputs, weight input *
      sprintTailTerminalLinear fixed children (sprintTailTerminalCentered number input head)) =
      sprintTailTerminalLinear fixed children (fun selected =>
        ∑ input ∈ inputs, weight input * sprintTailTerminalCentered number input head selected) := by
  let common := ∏ p ∈ fixed, (ordinaryPrimeDensity p : ℂ)
  let flag := sprintTailTerminalCentered number
  let term (input : ℕ) (selected : Finset ℕ) :=
    (sprintTailTerminalChildConstant children : ℂ) * flag input head selected +
      ∑ p ∈ children, (ordinaryPrimeDensity p : ℂ) * flag input head (insert p selected)
  have point (input : ℕ) :
      weight input * sprintTailTerminalLinear fixed children (flag input head) =
        common * ∑ selected ∈ fixed.powerset, (-1 : ℂ)^selected.card * (weight input * term input selected) := by
    change weight input * (common * ∑ selected ∈ fixed.powerset, (-1 : ℂ)^selected.card * term input selected) = _
    rw [mul_left_comm (weight input) common, mul_sum]
    congr 1
    apply sum_congr rfl
    intro selected _
    ring
  change (∑ input ∈ inputs, weight input * sprintTailTerminalLinear fixed children (flag input head)) = _
  simp_rw [point]
  rw [← mul_sum, sum_comm]
  unfold sprintTailTerminalLinear
  change common * _ = common * _
  congr 1
  apply sum_congr rfl
  intro selected _
  rw [← mul_sum]
  congr 1
  unfold term
  simp_rw [mul_add, mul_left_comm (weight _)]
  rw [sum_add_distrib, ← mul_sum]
  congr 1
  simp_rw [mul_sum, mul_left_comm (weight _)]
  rw [sum_comm] <;> rfl

#print axioms sprintTailTerminal_multiplier_eq_centered
#print axioms sprintTailTerminal_linear_sum

end

end UnifiedSievePilot
