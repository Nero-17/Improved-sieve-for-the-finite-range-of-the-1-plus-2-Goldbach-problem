import SprintCentralOrdinaryEarlyPairPrices
import SprintCentralOrdinaryLateEnvelopeArithmetic
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Finset Real ChenSections.LowerRowProof

noncomputable section

open private centralLateAPLogRatio from SprintCentralOrdinaryLateEnvelopeArithmetic

def centralEarlyPairBlockList (left right : ℕ) : List ℕ :=
  (centralVolumePrimePrefix 4603).filter fun p => decide (left < p ∧ p ≤ right)

theorem centralEarlyPairBlockList_nodup (left right : ℕ) :
    (centralEarlyPairBlockList left right).Nodup :=
  (centralVolumePrimePrefix_nodup _).filter _

theorem centralEarlyPairBlockList_toFinset (left right : ℕ) :
    (centralEarlyPairBlockList left right).toFinset = centralEarlyPairBlock left right := by
  ext p
  simp [centralEarlyPairBlockList, centralEarlyPairBlock]

theorem centralEarlyPairBlockList_card (left right : ℕ) :
    (centralEarlyPairBlock left right).card = (centralEarlyPairBlockList left right).length := by
  rw [← centralEarlyPairBlockList_toFinset,
    List.toFinset_card_of_nodup (centralEarlyPairBlockList_nodup left right)]

def centralEarlyPairBlockHarmonicRat (left right : ℕ) : ℚ :=
  ((centralEarlyPairBlockList left right).map fun p : ℕ => (p : ℚ)⁻¹).sum

theorem centralEarlyPairBlockHarmonicRat_cast (left right : ℕ) :
    (centralEarlyPairBlockHarmonicRat left right : ℝ) =
      centralEarlyPairBlockHarmonic (centralEarlyPairBlock left right) := by
  rw [centralEarlyPairBlockHarmonicRat, centralEarlyPairBlockHarmonic,
    ← centralEarlyPairBlockList_toFinset,
    List.sum_toFinset _ (centralEarlyPairBlockList_nodup left right)]
  induction centralEarlyPairBlockList left right with
  | nil => norm_num
  | cons p rest recurse =>
    change (((p : ℚ)⁻¹ + (rest.map fun q : ℕ => (q : ℚ)⁻¹).sum : ℚ) : ℝ) =
      (p : ℝ)⁻¹ + (rest.map fun q : ℕ => (q : ℝ)⁻¹).sum
    rw [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, recurse]

theorem centralEarlyPairBlock_reciprocal_bounds {left right q : ℕ}
    (member : q ∈ centralEarlyPairBlock left right) :
    (right : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ ∧ (q : ℝ)⁻¹ ≤ ((left : ℝ) + 1)⁻¹ := by
  obtain ⟨_, two, lower, upper, _⟩ := centralEarlyPairBlock_mem.mp member
  have positive : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  exact ⟨inv_anti₀ positive (by exact_mod_cast upper),
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_of_lt lower)⟩

def centralEarlyPairMinimum {left right : ℝ} (a : Bound left) (b : Bound right) :
    Bound (min left right) :=
  ⟨min a.lo b.lo, min a.hi b.hi, a.valid && b.valid, fun checked => by
    obtain ⟨goodA, goodB⟩ := Bool.and_eq_true_iff.mp checked
    have ha := a.sound goodA
    have hb := b.sound goodB
    push_cast
    exact ⟨min_le_min ha.1 hb.1, min_le_min ha.2 hb.2⟩⟩

def centralEarlyPairMaximum {left right : ℝ} (a : Bound left) (b : Bound right) :
    Bound (max left right) :=
  ⟨max a.lo b.lo, max a.hi b.hi, a.valid && b.valid, fun checked => by
    obtain ⟨goodA, goodB⟩ := Bool.and_eq_true_iff.mp checked
    have ha := a.sound goodA
    have hb := b.sound goodB
    push_cast
    exact ⟨max_le_max ha.1 hb.1, max_le_max ha.2 hb.2⟩⟩

def centralEarlyNaturalLog (n : ℕ) : Bound (Real.log (n : ℝ)) :=
  (centralLateAPLogRatio n 1).transport (by norm_num)

def centralEarlyPrimeDensityPrice (coordinate : ℝ) : ℝ :=
  (1 + 1.5 / coordinate) / coordinate

def centralEarlyPrimeDensityPriceBound {coordinate : ℝ} (coordinateBound : Bound coordinate) :
    Bound (centralEarlyPrimeDensityPrice coordinate) :=
  (((Bound.exact 1).add ((Bound.exact 1.5).divPos coordinateBound)).divPos coordinateBound).round.transport (by
    unfold centralEarlyPrimeDensityPrice
    norm_num)

def centralEarlyPairBlockHarmonicBound (left right : ℕ) :
    Bound (centralEarlyPairBlockHarmonic (centralEarlyPairBlock left right)) :=
  (Bound.exact (centralEarlyPairBlockHarmonicRat left right)).round.transport
     (centralEarlyPairBlockHarmonicRat_cast left right)

def centralEarlyPairBlockCountBound (left right : ℕ) :
    Bound ((centralEarlyPairBlock left right).card : ℝ) :=
  (Bound.exact ((centralEarlyPairBlockList left right).length : ℚ)).transport (by
    rw [centralEarlyPairBlockList_card]
    norm_cast)

#print axioms centralEarlyPairBlockHarmonicRat_cast
#print axioms centralEarlyPairBlock_reciprocal_bounds

end
end UnifiedSievePilot
