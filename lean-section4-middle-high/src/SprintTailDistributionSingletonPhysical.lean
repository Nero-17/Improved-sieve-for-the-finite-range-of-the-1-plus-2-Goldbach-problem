import SprintTailDistributionPhysicalFibers
import SprintTailDistributionMarkedFive
import SprintTailDistributionLastPrimeData
import SprintTailTerminalSecondary
import SprintTailTerminalSingletonTransport

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

set_option linter.concreteInstances false

def tailDistributionSingletonRootCount (N last : ℕ) (sample : ℕ → ℝ) : ℕ :=
  ((tailDistributionPreviousFiber N 1 last sample).filter (fun word => word.length = 1)).card

def tailDistributionSingletonMarkCount (N last : ℕ) (sample : ℕ → ℝ) : ℕ :=
  ((tailDistributionMarkedFiber N last sample).filter (fun entry => entry.2 = [])).card

private theorem tail_single_word {word : List ℕ} (rank : word.length = 1) :
    word = [word.headD 0] := by
  cases word with
  | nil => simp at rank
  | cons head rest =>
    cases rest with
    | nil => rfl
    | cons next rest => simp at rank

theorem tailDistributionSingletonRootCount_le [GeneralizedRiemannHypothesis] {N last : ℕ}
    (tail : 280 ≤ log (N : ℝ)) (sample : ℕ → ℝ)
    (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    tailDistributionSingletonRootCount N last sample ≤
      (ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊).card := by
  let words := (tailDistributionPreviousFiber N 1 last sample).filter (fun word => word.length = 1)
  let key (word : List ℕ) := word.headD 0
  have injective : Set.InjOn key (words : Set (List ℕ)) := by
    intro left inLeft right inRight same
    have leftRank : left.length = 1 := (mem_filter.mp inLeft).2
    have rightRank : right.length = 1 := (mem_filter.mp inRight).2
    exact (tail_single_word leftRank).trans ((congrArg (fun p => [p]) same).trans (tail_single_word rightRank).symm)
  have supported : words.image key ⊆ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊ := by
    intro p hp
    obtain ⟨word, inWords, rfl⟩ := mem_image.mp hp
    obtain ⟨inFiber, rank⟩ := mem_filter.mp inWords
    have structureFacts := tailDistributionPreviousFiber_support tail (by decide : 0 < (1 : ℕ)) sample unit inFiber
    have present : key word ∈ word.toFinset := by
      apply List.mem_toFinset.mpr
      have equal : word = [key word] := tail_single_word rank
      exact equal.symm ▸ List.mem_singleton.mpr rfl
    exact (mem_filter.mp (structureFacts.2.1 present)).1
  have down := card_le_card supported
  rw [card_image_of_injOn injective] at down
  exact down

theorem tailDistributionSingletonMarkCount_le (N last : ℕ) (sample : ℕ → ℝ) :
    tailDistributionSingletonMarkCount N last sample ≤ (ordinaryPrunedLowMarkIndices N).card := by
  let entries := (tailDistributionMarkedFiber N last sample).filter (fun entry => entry.2 = [])
  have injective : Set.InjOn Prod.fst (entries : Set (ℕ × List ℕ)) := by
    intro left inLeft right inRight equal
    have leftEmpty : left.2 = [] := (mem_filter.mp inLeft).2
    have rightEmpty : right.2 = [] := (mem_filter.mp inRight).2
    exact Prod.ext equal (leftEmpty.trans rightEmpty.symm)
  have supported : entries.image Prod.fst ⊆ ordinaryPrunedLowMarkIndices N := by
    intro p member
    obtain ⟨⟨q, word⟩, inEntries, rfl⟩ := mem_image.mp member
    exact (tailDistributionMarkedFiber_mem.mp (mem_filter.mp inEntries).1).1
  have down := card_le_card supported
  rw [card_image_of_injOn injective] at down
  exact down

/-- Separate the two singleton ranks from all other true entries at a fixed
last tested prime, retaining the one-half weight of marked entries. -/
theorem tailDistributionFiberCount_split_singleton [GeneralizedRiemannHypothesis] {N last : ℕ}
    (tail : 280 ≤ log (N : ℝ)) (sample : ℕ → ℝ)
    (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    ((tailDistributionPreviousFiber N 1 last sample).card : ℝ) +
        ((tailDistributionMarkedFiber N last sample).card : ℝ) / 2 =
      (((tailDistributionPreviousFiber N 1 last sample).filter (fun w => 3 ≤ w.length)).card : ℝ) +
        (((tailDistributionMarkedFiber N last sample).filter (fun entry => 2 ≤ entry.2.length)).card : ℝ) / 2 +
        (tailDistributionSingletonRootCount N last sample : ℝ) +
        (tailDistributionSingletonMarkCount N last sample : ℝ) / 2 := by
  let roots := tailDistributionPreviousFiber N 1 last sample
  let marked := tailDistributionMarkedFiber N last sample
  have rootFilters : roots.filter (fun w => ¬w.length = 1) = roots.filter (fun w => 3 ≤ w.length) := by
    ext w
    simp only [mem_filter]
    constructor
    · rintro ⟨member, notSingleton⟩
      refine ⟨member, ?_⟩
      have parity : w.length % 2 = 1 :=
        (tailDistributionPreviousFiber_support tail (by decide : 0 < (1 : ℕ)) sample unit member).2.2.1
      omega
    · rintro ⟨member, rank⟩
      exact ⟨member, by omega⟩
  have markFilters : marked.filter (fun entry => ¬entry.2 = []) =
      marked.filter (fun entry => 2 ≤ entry.2.length) := by
    ext entry
    rcases entry with ⟨mark, w⟩
    simp only [mem_filter]
    refine ⟨fun ⟨member, nonempty⟩ => ⟨member, ?_⟩, fun ⟨member, large⟩ => ⟨member, ?_⟩⟩
    · obtain ⟨markIn, wIn⟩ := tailDistributionMarkedFiber_mem.mp member
      have prime := (tail_distribution_lowMark_support markIn).1
      have parity := (tailDistributionPreviousFiber_support tail prime.pos sample unit wIn).2.2.1
      rw [ite_eq_right prime.ne_one] at parity
      have nonzero : w.length ≠ 0 := fun zero => nonempty (List.length_eq_zero_iff.mp zero)
      omega
    · intro empty
      simp [empty] at large
  have rootParts := card_filter_add_card_filter_not (s := roots) (fun w => w.length = 1)
  have markParts := card_filter_add_card_filter_not (s := marked) (fun entry => entry.2 = [])
  rw [rootFilters] at rootParts
  rw [markFilters] at markParts
  have rootReal := congrArg (fun n : ℕ => (n : ℝ)) rootParts
  have markReal := congrArg (fun n : ℕ => (n : ℝ)) markParts
  push_cast at rootReal markReal
  change (((roots.filter (fun w => w.length = 1)).card : ℝ) +
    ((roots.filter (fun w => 3 ≤ w.length)).card : ℝ)) = (roots.card : ℝ) at rootReal
  change (((marked.filter (fun entry => entry.2 = [])).card : ℝ) +
    ((marked.filter (fun entry => 2 ≤ entry.2.length)).card : ℝ)) = (marked.card : ℝ) at markReal
  change (roots.card : ℝ) + (marked.card : ℝ) / 2 =
    ((roots.filter (fun w => 3 ≤ w.length)).card : ℝ) +
    ((marked.filter (fun entry => 2 ≤ entry.2.length)).card : ℝ) / 2 +
    ((roots.filter (fun w => w.length = 1)).card : ℝ) +
    ((marked.filter (fun entry => entry.2 = [])).card : ℝ) / 2
  linarith only [rootReal, markReal]

private theorem tail_singleton_childMass_nonnegative (last : ℕ) :
    0 ≤ sprintTailTerminalChildMass (tailLastPrimeChildren last) := by
  unfold sprintTailTerminalChildMass
  refine add_nonneg (abs_nonneg _) (sum_nonneg ?_)
  intro p member
  have large : (11 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp member).2.1
  unfold ordinaryPrimeDensity
  exact sub_nonneg.mpr ((div_le_one (by linarith only [large])).mpr (by linarith only [large]))

set_option maxHeartbeats 1200000 in
/-- The true rank-one root and rank-zero marked fibers contribute at most
the rectangular count in the singleton estimate. -/
theorem tailDistributionSingleton_weights_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 280 ≤ log (N : ℝ)) (sample : ℕ → ℝ)
    (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    let length := log (N : ℝ)
    let height := exp ((3 / 32) * length)
    let deadline := exp ((21 / 80) * length)
    (∑ last ∈ ordinaryPrimePrefix ⌊height⌋₊,
      ((tailDistributionSingletonRootCount N last sample : ℝ) +
        (tailDistributionSingletonMarkCount N last sample : ℝ) / 2) *
          sprintTailTerminalChildMass (tailLastPrimeChildren last)) ≤
      (height + tailDistributionPrimeCount deadline / 2) *
        tailDistributionPrimeCount height * (tailDistributionPrimeCount height + 1) := by
  dsimp only
  let length := log (N : ℝ)
  let height := exp ((3 / 32) * length)
  let deadline := exp ((21 / 80) * length)
  let coordinates := ordinaryPrimePrefix ⌊height⌋₊
  let shortCount := tailDistributionPrimeCount height
  let markCount := tailDistributionPrimeCount deadline
  have lengthPositive : 0 < length := by dsimp [length]; linarith only [tail]
  have shortPrime (p : ℕ) (hp : p ∈ coordinates) :
      p ∈ (Icc 0 ⌊height⌋₊).filter Nat.Prime := by
    obtain ⟨inside, _, prime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le p, Nat.lt_succ_iff.mp (mem_range.mp inside)⟩, prime⟩
  have coordinateCount : (coordinates.card : ℝ) ≤ shortCount := by
    unfold shortCount tailDistributionPrimeCount
    exact_mod_cast card_le_card (show coordinates ⊆ (Icc 0 ⌊height⌋₊).filter Nat.Prime from shortPrime)
  have logLarge : 105 / 4 ≤ log height := by
    rw [show log height = (3 / 32) * length by exact log_exp _]
    change 105 / 4 ≤ (3 / 32) * log (N : ℝ)
    linarith only [tail]
  have heightLarge : 14938 ≤ height := (by norm_num : (14938 : ℝ) ≤ 10^11).trans
    (by
      have room : 26.25 ≤ log height := (by norm_num : (26.25 : ℝ) ≤ 105 / 4).trans logLarge
      have expRoom := sprintTailOrdinaryCutoffExp_large (logCutoff := log height) room
      rwa [exp_log (show 0 < height from exp_pos _)] at expRoom)
  have shortToHeight : shortCount ≤ height := by
    have actual := tail_distribution_primeCount_large heightLarge logLarge
    refine actual.trans ((div_le_iff₀ (by linarith only [logLarge])).mpr ?_)
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left
      (show 1.058 ≤ log height by linarith only [logLarge]) (show 0 ≤ height from (exp_pos _).le)
  have marksCount : ((ordinaryPrunedLowMarkIndices N).card : ℝ) ≤ markCount := by
    have contained : ordinaryPrunedLowMarkIndices N ⊆ (Icc 0 ⌊deadline⌋₊).filter Nat.Prime := by
      intro p member
      obtain ⟨prime, _, below⟩ := tail_distribution_lowMark_support member
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le p,
        (Nat.le_floor_iff (exp_pos _).le).mpr below⟩, prime⟩
    unfold markCount tailDistributionPrimeCount
    exact_mod_cast card_le_card contained
  have massBound (last : ℕ) (member : last ∈ coordinates) :
      sprintTailTerminalChildMass (tailLastPrimeChildren last) ≤ shortCount + 1 := by
    have lastUpper := (mem_Icc.mp (mem_filter.mp (shortPrime last member)).1).2
    have contained : tailLastPrimeChildren last ⊆ (Icc 0 ⌊height⌋₊).filter Nat.Prime := by
      intro p present
      obtain ⟨below, _, prime⟩ := mem_filter.mp present
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le p,
        (Nat.le_of_lt (mem_range.mp below)).trans lastUpper⟩, prime⟩
    have cardinal : ((tailLastPrimeChildren last).card : ℝ) ≤ shortCount := by
      unfold shortCount tailDistributionPrimeCount
      exact_mod_cast card_le_card contained
    have mass := sprintTailTerminal_childMass_le_card (children := tailLastPrimeChildren last) (fun p hp =>
      le_trans (by decide : 3 ≤ 11) (mem_filter.mp hp).2.1)
    exact mass.trans (add_le_add cardinal le_rfl)
  have shortNN : 0 ≤ shortCount := by unfold shortCount tailDistributionPrimeCount; positivity
  have markNN : 0 ≤ markCount := by unfold markCount tailDistributionPrimeCount; positivity
  have outsideNN : 0 ≤ height + markCount / 2 := add_nonneg (exp_pos _).le (by positivity)
  have each (last : ℕ) (member : last ∈ coordinates) :
      ((tailDistributionSingletonRootCount N last sample : ℝ) +
        (tailDistributionSingletonMarkCount N last sample : ℝ) / 2) *
        sprintTailTerminalChildMass (tailLastPrimeChildren last) ≤
      (height + markCount / 2) * (shortCount + 1) := by
    have rootCast : (tailDistributionSingletonRootCount N last sample : ℝ) ≤ (coordinates.card : ℝ) :=
      Nat.cast_le.mpr (tailDistributionSingletonRootCount_le tail sample unit)
    have markedCast : (tailDistributionSingletonMarkCount N last sample : ℝ) ≤
          (ordinaryPrunedLowMarkIndices N).card :=
      Nat.cast_le.mpr (tailDistributionSingletonMarkCount_le N last sample)
    have totalCount := add_le_add (rootCast.trans (coordinateCount.trans shortToHeight))
      (div_le_div_of_nonneg_right (markedCast.trans marksCount) (show (0 : ℝ) ≤ 2 by norm_num))
    exact mul_le_mul totalCount (massBound last member) (tail_singleton_childMass_nonnegative last) outsideNN
  change (∑ last ∈ coordinates, _) ≤ (height + markCount / 2) * shortCount * (shortCount + 1)
  calc
    _ ≤ ∑ last ∈ coordinates, (height + markCount / 2) * (shortCount + 1) := sum_le_sum each
    _ = (coordinates.card : ℝ) * ((height + markCount / 2) * (shortCount + 1)) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ shortCount * ((height + markCount / 2) * (shortCount + 1)) :=
      mul_le_mul_of_nonneg_right coordinateCount (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
/-- Join the true singleton block count and the untested-column allowance
in the units of the pointwise count price. -/
theorem tailDistributionSingleton_combinedCount_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 280 ≤ log (N : ℝ)) (sample : ℕ → ℝ)
    (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) (effective : ℝ) :
    let length := log (N : ℝ)
    (∑ last ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊,
      ((tailDistributionSingletonRootCount N last sample : ℝ) +
        (tailDistributionSingletonMarkCount N last sample : ℝ) / 2) *
          sprintTailTerminalChildMass (tailLastPrimeChildren last)) + 24 * exp ((21 / 80) * length) ≤
      exp (effective * length) * sprintTailTerminalSingletonShape effective length := by
  dsimp only
  let length := log (N : ℝ)
  let height := exp ((3 / 32) * length)
  let deadline := exp ((21 / 80) * length)
  have lengthPositive : 0 < length := by dsimp [length]; linarith only [tail]
  have logHeight : 105 / 4 ≤ log height := by
    rw [show log height = (3 / 32) * length from log_exp _]
    change 105 / 4 ≤ (3 / 32) * log (N : ℝ)
    linarith only [tail]
  have logDeadline : 105 / 4 ≤ log deadline := by
    rw [show log deadline = (21 / 80) * length from log_exp _]
    change 105 / 4 ≤ (21 / 80) * log (N : ℝ)
    linarith only [tail]
  have heightLarge : 14938 ≤ height :=
    (by norm_num : (14938 : ℝ) ≤ 10^11).trans
      (by
        have room : 26.25 ≤ log height := (by norm_num : (26.25 : ℝ) ≤ 105 / 4).trans logHeight
        have expRoom := sprintTailOrdinaryCutoffExp_large (logCutoff := log height) room
        rwa [exp_log (show 0 < height from exp_pos _)] at expRoom)
  have deadlineLarge : 14938 ≤ deadline :=
    (by norm_num : (14938 : ℝ) ≤ 10^11).trans
      (by
        have room : 26.25 ≤ log deadline := (by norm_num : (26.25 : ℝ) ≤ 105 / 4).trans logDeadline
        have expRoom := sprintTailOrdinaryCutoffExp_large (logCutoff := log deadline) room
        rwa [exp_log (show 0 < deadline from exp_pos _)] at expRoom)
  have shortCountPositive : 1 ≤ tailDistributionPrimeCount height := by
    have twoBelow : (2 : ℝ) ≤ height := (by norm_num : (2 : ℝ) ≤ 14938).trans heightLarge
    have member : 2 ∈ (Icc 0 ⌊height⌋₊).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,
        (Nat.le_floor_iff (show 0 ≤ height from (exp_pos _).le)).mpr (by exact_mod_cast twoBelow)⟩,
        Nat.prime_two⟩
    unfold tailDistributionPrimeCount
    exact_mod_cast (Finset.card_pos.mpr ⟨2, member⟩)
  have shortUpper := tail_distribution_primeCount_large heightLarge logHeight
  have markUpper := tail_distribution_primeCount_large deadlineLarge logDeadline
  rw [show log height = (3 / 32) * length from log_exp _] at shortUpper
  rw [show log deadline = (21 / 80) * length from log_exp _] at markUpper
  have estimate := sprintTailTerminal_singleton_count_le (effective := effective) lengthPositive
    shortCountPositive shortUpper markUpper (tailDistributionSingleton_weights_le tail sample unit)
    (show 3 * deadline ≤ 3 * deadline from le_rfl)
  have multiplied := (div_le_iff₀ (exp_pos _)).mp estimate
  have restore : 8 * (3 * deadline) = 24 * deadline := by ring
  rw [restore, mul_comm (sprintTailTerminalSingletonShape effective length)] at multiplied
  exact multiplied

#print axioms tailDistributionSingletonRootCount_le
#print axioms tailDistributionFiberCount_split_singleton
#print axioms tailDistributionSingleton_weights_le
#print axioms tailDistributionSingleton_combinedCount_le

end
end UnifiedSievePilot
