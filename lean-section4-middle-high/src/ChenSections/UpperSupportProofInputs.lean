import Mathlib

namespace ChenSections.UpperSupportProof

noncomputable section

/-- Integrated von Mangoldt sum with the strict cutoff used in Section 3. -/
def integratedPsi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range ⌈x⌉₊, (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n

/-- The integration constant is independent of the real endpoint. -/
def integratedError (c x : ℝ) : ℝ :=
  integratedPsi x - (x^2/2 - x * Real.log (2*Real.pi) + c)

def IntegratedPsiBound : Prop :=
  ∃ c : ℝ, ∀ x : ℝ, 18 ≤ x → |integratedError c x| ≤ 0.047 * x^(3/2 : ℝ)

/-- The left derivative of the finite ramp sum at an integer excludes
the jump there. This is the convention required by the interval [u,v). -/
def psiLeft (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range ⌈x⌉₊, ArithmeticFunction.vonMangoldt n

def slopeError (x : ℝ) : ℝ := psiLeft x - (x - Real.log (2*Real.pi))

def integerInterval (u v : ℝ) : Finset ℕ :=
  (Finset.range ⌈v⌉₊).filter (fun n : ℕ => u ≤ (n:ℝ))

def primeInterval (u v : ℝ) : Finset ℕ := (integerInterval u v).filter Nat.Prime

theorem mem_integerInterval {u v : ℝ} {n : ℕ} :
    n ∈ integerInterval u v ↔ u ≤ (n:ℝ) ∧ (n:ℝ) < v := by
  simp only [integerInterval, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil, and_comm]

theorem mem_primeInterval {u v : ℝ} {n : ℕ} :
    n ∈ primeInterval u v ↔ n.Prime ∧ u ≤ (n:ℝ) ∧ (n:ℝ) < v := by
  simp only [primeInterval, Finset.mem_filter, mem_integerInterval]
  tauto

def harmonicErrorBudget (u v : ℝ) : ℝ :=
  (0.44*u^(-1/4:ℝ) + 0.36*u^(-1/2:ℝ)) / Real.log u +
  (0.48*v^(-1/4:ℝ) + 0.36*v^(-1/2:ℝ)) / Real.log v

end
end ChenSections.UpperSupportProof
