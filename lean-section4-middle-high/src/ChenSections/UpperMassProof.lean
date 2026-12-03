import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Construction of the classical linear sieve functions by the method of
steps. The integral at a real argument depends only on values at least one
unit earlier. Thus a finite number of steps gives the exact function values. -/

namespace ChenSections.UpperMassProof

noncomputable section

open Real Set MeasureTheory

def sieveConstant : ℝ := 2 * exp eulerMascheroniConstant

def profiles : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun s => sieveConstant / s, fun _ => 0)
  | n + 1 =>
    (fun s => (sieveConstant + ∫ t in (2 : ℝ)..max 2 (s - 1), (profiles n).2 t) / s,
     fun s => (∫ t in (1 : ℝ)..max 1 (s - 1), (profiles n).1 t) / s)

theorem profiles_stable (n : ℕ) (s : ℝ) (hs : s ≤ n + 2) :
    (profiles (n + 1)).1 s = (profiles n).1 s ∧
      (profiles (n + 1)).2 s = (profiles n).2 s := by
  induction n generalizing s with
  | zero =>
    have h₁ : s - 1 ≤ 1 := by norm_num at hs; linarith
    simp [profiles, max_eq_left h₁]
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    push_cast at hs
    have h₂ : (∫ t in (2 : ℝ)..max 2 (s-1), (profiles (n+1)).2 t) =
        ∫ t in (2 : ℝ)..max 2 (s-1), (profiles n).2 t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (le_max_left _ _)] at ht
      exact (ih t (ht.2.trans (max_le (by linarith) (by linarith)))).2
    have h₁ : (∫ t in (1 : ℝ)..max 1 (s-1), (profiles (n+1)).1 t) =
        ∫ t in (1 : ℝ)..max 1 (s-1), (profiles n).1 t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (le_max_left _ _)] at ht
      exact (ih t (ht.2.trans (max_le (by linarith) (by linarith)))).1
    exact ⟨congrArg (fun x => (sieveConstant+x)/s) h₂, congrArg (fun x => x/s) h₁⟩

theorem profiles_agree {n k : ℕ} (hnk : n ≤ k) (s : ℝ) (hs : s ≤ n + 2) :
    (profiles k).1 s = (profiles n).1 s ∧ (profiles k).2 s = (profiles n).2 s := by
  induction k, hnk using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ k hk ih =>
    have hk' : (n : ℝ) ≤ k := by exact_mod_cast hk
    have hs' : s ≤ k + 2 := by linarith
    have h := profiles_stable k s hs'
    exact ⟨h.1.trans ih.1, h.2.trans ih.2⟩

def upperFunction (s : ℝ) : ℝ := (profiles ⌈s⌉₊).1 s
def lowerFunction (s : ℝ) : ℝ := (profiles ⌈s⌉₊).2 s

theorem functions_eq_profiles (n : ℕ) (s : ℝ) (hs : s ≤ n + 2) :
    upperFunction s = (profiles n).1 s ∧ lowerFunction s = (profiles n).2 s := by
  rcases le_total n ⌈s⌉₊ with h | h
  · exact profiles_agree h s hs
  · have hceil := Nat.le_ceil s
    have h' := profiles_agree h s (by linarith)
    exact ⟨h'.1.symm, h'.2.symm⟩

theorem upper_initial {s : ℝ} (hs : s ∈ Icc 1 3) : s * upperFunction s = sieveConstant := by
  have h := (functions_eq_profiles 1 s (by norm_num; exact hs.2)).1
  have hp : 0 < s := by linarith [hs.1]
  rw [h]
  simp [profiles]
  field_simp

theorem lower_initial {s : ℝ} (hs : s ≤ 2) : lowerFunction s = 0 := by
  exact (functions_eq_profiles 0 s (by simpa using hs)).2

theorem upper_delay {s : ℝ} (hs : 3 ≤ s) :
    s * upperFunction s = sieveConstant + ∫ t in (2 : ℝ)..(s-1), lowerFunction t := by
  have hceil := Nat.le_ceil s
  have hprofile := (functions_eq_profiles (⌈s⌉₊+1) s (by push_cast; linarith)).1
  rw [hprofile]
  change s * ((sieveConstant + ∫ t in (2 : ℝ)..max 2 (s-1), (profiles ⌈s⌉₊).2 t) / s) = _
  rw [max_eq_right (by linarith)]
  have hcancel (v : ℝ) : s * (v/s) = v := by field_simp [show s ≠ 0 by linarith]
  rw [hcancel]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by linarith)] at ht
  exact (functions_eq_profiles ⌈s⌉₊ t (by linarith [ht.2])).2.symm

theorem lower_delay {s : ℝ} (hs : 2 ≤ s) :
    s * lowerFunction s = ∫ t in (1 : ℝ)..(s-1), upperFunction t := by
  have hceil := Nat.le_ceil s
  have hprofile := (functions_eq_profiles (⌈s⌉₊+1) s (by push_cast; linarith)).2
  rw [hprofile]
  change s * ((∫ t in (1 : ℝ)..max 1 (s-1), (profiles ⌈s⌉₊).1 t) / s) = _
  rw [max_eq_right (by linarith)]
  have hcancel (v : ℝ) : s * (v/s) = v := by field_simp [show s ≠ 0 by linarith]
  rw [hcancel]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by linarith)] at ht
  exact (functions_eq_profiles ⌈s⌉₊ t (by linarith [ht.2])).1.symm

end

end ChenSections.UpperMassProof
