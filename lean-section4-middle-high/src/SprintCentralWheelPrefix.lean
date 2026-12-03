import SprintTailOrdinaryWheel

namespace UnifiedSievePilot

open Finset

def centralWheelResidues : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}

def centralWheelResidueCount (residue : ℕ) : ℕ :=
  (centralWheelResidues.filter (· ≤ residue)).card

def centralWheelResidueSum (residue : ℕ) : ℕ :=
  ∑ j ∈ centralWheelResidues.filter (· ≤ residue), j

/-- Closed forms for the count and sum of indices coprime to 30. -/
def centralWheelCount (upto : ℕ) : ℕ :=
  8 * (upto / 30) + centralWheelResidueCount (upto % 30)

def centralWheelIndexSum (upto : ℕ) : ℕ :=
  120 * (upto / 30)^2 + 30 * (upto / 30) * centralWheelResidueCount (upto % 30) +
    centralWheelResidueSum (upto % 30)

private theorem centralWheelResidue_step :
    ∀ r : Fin 29,
      centralWheelResidueCount (r.val + 1) =
        centralWheelResidueCount r.val + (if (r.val + 1).Coprime 30 then 1 else 0) ∧
      centralWheelResidueSum (r.val + 1) =
        centralWheelResidueSum r.val + (if (r.val + 1).Coprime 30 then r.val + 1 else 0) := by
  decide +kernel

private theorem centralWheelResidue_zero : centralWheelResidueCount 0 = 0 ∧ centralWheelResidueSum 0 = 0 := by
  decide +kernel

private theorem centralWheelResidue_last : centralWheelResidueCount 29 = 8 ∧ centralWheelResidueSum 29 = 120 := by
  decide +kernel

private theorem centralWheelCoprime_mod (n : ℕ) : (n % 30).Coprime 30 ↔ n.Coprime 30 := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec 30 n, Nat.gcd_comm]

private theorem centralWheelPrefix_step (n : ℕ) :
    centralWheelCount (n + 1) = centralWheelCount n + (if (n + 1).Coprime 30 then 1 else 0) ∧
    centralWheelIndexSum (n + 1) = centralWheelIndexSum n + (if (n + 1).Coprime 30 then n + 1 else 0) := by
  unfold centralWheelCount centralWheelIndexSum
  simp only [← centralWheelCoprime_mod (n + 1)]
  have residue := Nat.mod_lt n (show 0 < (30 : ℕ) by decide)
  have reconstruct : n % 30 + 30 * (n / 30) = n := Nat.mod_add_div n 30
  by_cases before : n % 30 < 29
  · have nextMod : (n + 1) % 30 = n % 30 + 1 := by omega
    have nextDiv : (n + 1) / 30 = n / 30 := by omega
    obtain ⟨countStep, sumStep⟩ := centralWheelResidue_step ⟨n % 30, before⟩
    dsimp only at countStep sumStep
    simp only [nextMod, nextDiv, countStep, sumStep]
    split_ifs <;> constructor
    · ring
    · rw [show n + 1 = (n % 30 + 1) + 30 * (n / 30) by omega]
      ring
    · ring
    · ring
  · have last : n % 30 = 29 := by omega
    have nextMod : (n + 1) % 30 = 0 := by omega
    have nextDiv : (n + 1) / 30 = n / 30 + 1 := by omega
    simp only [nextMod, nextDiv, last, centralWheelResidue_zero.1, centralWheelResidue_zero.2,
      centralWheelResidue_last.1, centralWheelResidue_last.2, if_neg (by decide : ¬(0 : ℕ).Coprime 30),
      if_neg (by decide : ¬(0 : ℕ).Coprime 30)]
    constructor <;> ring

theorem centralWheelPrefix_exact (n : ℕ) :
    ((range (n + 1)).filter (fun m => m.Coprime 30)).card = centralWheelCount n ∧
      (∑ m ∈ (range (n + 1)).filter (fun m => m.Coprime 30), m) = centralWheelIndexSum n := by
  induction n with
  | zero => decide +kernel
  | succ n previous =>
    have step := centralWheelPrefix_step n
    constructor
    · rw [range_add_one]
      by_cases member : (n + 1).Coprime 30
      · rw [filter_insert, if_pos member,
          card_insert_of_notMem (fun present => notMem_range_self (mem_filter.mp present).1),
          previous.1, step.1, if_pos member]
      · rw [filter_insert, if_neg member, previous.1, step.1, if_neg member, Nat.add_zero]
    · rw [sum_filter, sum_range_succ, ← sum_filter, previous.2]
      exact step.2.symm

#print axioms centralWheelPrefix_exact

end UnifiedSievePilot
