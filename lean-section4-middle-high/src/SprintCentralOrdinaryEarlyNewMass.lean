import SprintCentralOrdinaryEarlyPairData
import SprintCentralOrdinaryEarlyHarmonic

namespace UnifiedSievePilot

open Finset Real ChenSections.SectionFour ChenSections.MiddleRevised ChenSections.LowerRowProof

noncomputable section

/-- The remaining prime harmonic mass after the frozen prefix. -/
def centralEarlyNewMassEnvelope (length : ℝ) : ℝ :=
  centralEarlyHarmonicEnvelope length - shortReciprocalPrefix 4603

theorem centralEarly_new_reciprocals_le {length : ℝ} (lower : 90 ≤ length) (upper : length ≤ 108) :
    reciprocalPrimeMass 4603 (exp ((3 / 32) * length)) ≤ centralEarlyNewMassEnvelope length := by
  have order : (4603 : ℝ) ≤ exp ((3 / 32) * length) :=
    (by norm_num : (4603 : ℝ) ≤ 4607).trans (centralOrdinaryLabel_cutoff_bounds lower upper).1
  have actual := centralHarmonicPrefix_add_mass order
  change shortReciprocalPrefix (exp ((3 / 32) * length)) =
    shortReciprocalPrefix 4603 + reciprocalPrimeMass 4603 (exp ((3 / 32) * length)) at actual
  exact (le_sub_iff_add_le.mpr (by linarith only [actual, centralEarlyHarmonic_le lower upper]))

theorem centralEarly_frozenPrefix_eq :
    shortReciprocalPrefix 4603 = 1 / 2 + centralEarlyPairBlockHarmonic (centralEarlyPairBlock 2 4603) := by
  classical
  have support : (Icc 0 4603).filter Nat.Prime = insert 2 (centralEarlyPairBlock 2 4603) := by
    ext p
    simp only [mem_filter, mem_Icc, Nat.zero_le, true_and, mem_insert, centralEarlyPairBlock_mem]
    constructor
    · rintro ⟨upper, prime⟩
      rcases eq_or_lt_of_le prime.two_le with equal | above
      · exact Or.inl equal.symm
      · exact Or.inr ⟨prime, above, above, upper, upper⟩
    · rintro (rfl | ⟨prime, _, _, upper, _⟩)
      · exact ⟨by decide, Nat.prime_two⟩
      · exact ⟨upper, prime⟩
  have missing : 2 ∉ centralEarlyPairBlock 2 4603 := by simp [centralEarlyPairBlock_mem]
  unfold shortReciprocalPrefix centralEarlyPairBlockHarmonic
  have floor : ⌊(4603 : ℝ)⌋₊ = 4603 := by norm_num
  rw [floor, support, sum_insert missing]
  simp only [Nat.cast_ofNat, one_div]

def centralEarlyFrozenPrefixBound : Bound (shortReciprocalPrefix 4603) :=
  ((Bound.exact (1 / 2)).add (centralEarlyPairBlockHarmonicBound 2 4603)).round.transport
    (by rw [centralEarly_frozenPrefix_eq]; norm_num)

#print axioms centralEarly_new_reciprocals_le
#print axioms centralEarly_frozenPrefix_eq

end
end UnifiedSievePilot
