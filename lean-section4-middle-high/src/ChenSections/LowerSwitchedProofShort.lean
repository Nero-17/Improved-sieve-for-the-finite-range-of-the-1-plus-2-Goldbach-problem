import ChenSections.LowerSwitchedProofFactorization
import ChenSections.SharedWindowsAverage

namespace ChenSections.LowerSwitchedProofShort

open LowerSwitchedProofMellin LowerSwitchedProofFactorization PrimitiveCharacters SharedWindows
open scoped BigOperators
noncomputable section

def shortColumn {f : ℕ} (N : ℕ) (χ : DirichletCharacter ℂ f) (a b v : ℝ) : ℂ :=
  column (shortPrimes N a b) (fun q => χ (q:ZMod f)) (critical v)

def longColumn {f : ℕ} (N : ℕ) (χ : DirichletCharacter ℂ f) (a v : ℝ) : ℂ :=
  column (longPrimes N) (fun p => (LowerSwitchedProof.longWindow a (Real.log p):ℂ)*χ (p:ZMod f))
    (critical v)

private theorem weight_norm (v : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖(n:ℂ)^(-critical v)‖ ≤ 1/Real.sqrt (n:ℝ) := by
  have hr : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hr,Complex.neg_re,
    critical_re,Real.rpow_neg hr.le,Real.sqrt_eq_rpow]
  simp only [one_div,le_refl]

theorem short_first (N : ℕ) {f : ℕ} (hf : Squarefree f) (hodd : Odd f) (v : ℝ) :
    (∑ χ ∈ primitiveFamily f, ‖shortColumn N χ (65/16) 9 v‖)/(f.totient:ℝ) ≤
      density f * 0.94 + Real.sqrt (density f * correction f)*60 := by
  have h := primitive_first_average hf hodd (s:=shortPrimes N (65/16) 9) (fun q => (q:ℂ)^(-critical v))
    (fun q hq => by
      obtain ⟨hp,hl,hu⟩ := (Finset.mem_filter.mp hq).2
      exact ⟨hp,by linarith,hu⟩)
    (fun q hq => weight_norm v (Finset.mem_filter.mp hq).2.1.pos)
  simpa only [shortColumn,column,mul_comm] using h

theorem short_second (N : ℕ) {f : ℕ} (hf : Squarefree f) (hodd : Odd f) (v : ℝ) :
    (∑ χ ∈ primitiveFamily f, ‖shortColumn N χ 9 12.625 v‖)/(f.totient:ℝ) ≤
      density f * 0.60 + Real.sqrt (density f * correction f)*229 := by
  have h := primitive_second_average hf hodd (s:=shortPrimes N 9 12.625) (fun q => (q:ℂ)^(-critical v))
    (fun q hq => by
      obtain ⟨hp,hl,hu⟩ := (Finset.mem_filter.mp hq).2
      exact ⟨hp,hl.le,hu⟩)
    (fun q hq => weight_norm v (Finset.mem_filter.mp hq).2.1.pos)
  simpa only [shortColumn,column,mul_comm] using h

end
end ChenSections.LowerSwitchedProofShort
