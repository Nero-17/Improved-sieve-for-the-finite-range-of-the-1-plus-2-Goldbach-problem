import OrdinaryHighCenteredColumns
import OrdinaryHighHeadMoments
import OrdinaryMarkedCharacterColumn
import OrdinaryVirtualSquareVolume

namespace UnifiedSievePilot

open Finset Real
open ChenSections.LowerSwitchedProofCharacters (modulus)
open ChenSections.PrimitiveCharacters (primitiveFamily)
open scoped Classical

noncomputable section

def ordinaryHighActiveHead (N : ℕ) : Finset ℕ :=
  ordinaryHighSpectrumHead.filter (fun p => ¬ p ∣ N)

def ordinaryHighMarkedPrunedInputs (N mark : ℕ) : Finset ℕ :=
  ((range N).filter (fun n => n.Coprime N ∧ ∀ p ∈ ordinaryPilotPruningBases, ¬ p ∣ n)).filter
    (fun n => mark ∣ N - n)

/-- Unnormalized physical mixed term for a fixed set of selected centered
square factors. Head survival and the marked congruence use the actual
pruned Mangoldt inputs. -/
def ordinaryHighCenteredPhysicalTerm (N mark : ℕ) (selected : Finset ℕ) : ℂ :=
  ∑ n ∈ ordinaryPrunedHighHeadInputs N mark ordinaryPilotPruningBases,
    (ordinaryMangoldtWeight N n : ℂ) * ∏ p ∈ selected, (ordinaryCentered p (p ∣ N - n) : ℂ)

private theorem ordinaryHighCenteredPhysicalTerm_unfilter (N mark : ℕ) (selected : Finset ℕ) :
    ordinaryHighCenteredPhysicalTerm N mark selected =
      ∑ n ∈ ordinaryHighMarkedPrunedInputs N mark, (ordinaryMangoldtWeight N n : ℂ) *
        ((if ∀ p ∈ ordinaryHighActiveHead N, ¬ p ∣ N - n then (1 : ℂ) else 0) *
          ∏ p ∈ selected, (ordinaryCentered p (p ∣ N - n) : ℂ)) := by
  have exactInputs : ordinaryPrunedHighHeadInputs N mark ordinaryPilotPruningBases =
      (ordinaryHighMarkedPrunedInputs N mark).filter (fun n => ∀ p ∈ ordinaryHighActiveHead N, ¬ p ∣ N - n) := by
    ext n
    simp only [ordinaryPrunedHighHeadInputs, ordinaryHighMarkedPrunedInputs, ordinaryHighActiveHead,
      ordinaryHighSpectrumHead, mem_filter, and_assoc]
    simp_rw [and_imp]
  unfold ordinaryHighCenteredPhysicalTerm
  rw [exactInputs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  split <;> simp_all

theorem ordinaryHighCenteredPhysicalTerm_eq (N mark : ℕ) (selected : Finset ℕ)
    (separate : Disjoint (ordinaryHighActiveHead N) selected)
    (primes : ∀ p ∈ ordinaryHighActiveHead N ∪ selected, p.Prime)
    (large : ∀ p ∈ ordinaryHighActiveHead N, 3 ≤ p)
    (supported : ordinaryHighActiveHead N ∪ selected ⊆ ordinaryPilotPruningBases)
    (numberActive : ∀ p ∈ selected, ¬ p ∣ N) :
    ordinaryHighCenteredPhysicalTerm N mark selected =
      ∑ conductor ∈ (ordinaryHighActiveHead N).powerset,
        (ordinaryHighHeadExpansionCoefficient (ordinaryHighActiveHead N) conductor : ℂ) *
          (-1 : ℂ) ^ (conductor ∪ selected).card *
          ∑ χ ∈ primitiveFamily (modulus (conductor ∪ selected)),
            ordinaryMarkedPrunedCharacterColumn N mark (modulus (conductor ∪ selected)) χ := by
  have numberUnit : N.Coprime (modulus (ordinaryHighActiveHead N ∪ selected)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p member
    have notDivides : ¬ p ∣ N := by
      rcases Finset.mem_union.mp member with inHead | inSquare
      · exact (Finset.mem_filter.mp inHead).2
      · exact numberActive p inSquare
    exact ((primes p member).coprime_iff_not_dvd.mpr notDivides).symm
  have inputUnit (n : ℕ) (member : n ∈ ordinaryHighMarkedPrunedInputs N mark) :
      n ≤ N ∧ n.Coprime (modulus (ordinaryHighActiveHead N ∪ selected)) := by
    have pruned := Finset.mem_filter.mp (Finset.mem_filter.mp member).1
    refine ⟨(Finset.mem_range.mp pruned.1).le, Nat.coprime_prod_right_iff.mpr ?_⟩
    intro p primeMember
    exact ((primes p primeMember).coprime_iff_not_dvd.mpr (pruned.2.2 p (supported primeMember))).symm
  rw [ordinaryHighCenteredPhysicalTerm_unfilter, ordinaryHighCenteredColumns_eq
    (ordinaryHighMarkedPrunedInputs N mark) (fun n => (ordinaryMangoldtWeight N n : ℂ))
    (ordinaryHighActiveHead N) selected separate primes large numberUnit inputUnit]
  simp only [ordinaryMarkedPrunedCharacterColumn, ordinaryHighMarkedPrunedInputs, Int.cast_natCast]

#print axioms ordinaryHighCenteredPhysicalTerm_eq

end

end UnifiedSievePilot
