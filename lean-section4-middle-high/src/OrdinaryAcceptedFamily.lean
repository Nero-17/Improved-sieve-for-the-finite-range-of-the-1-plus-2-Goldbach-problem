import OrdinaryRosser
import OrdinarySpectrum
import Lean.Elab.Tactic.Omega

namespace UnifiedSievePilot

private theorem ordinary_sorted_sublist_label_le {label : ℕ → ℝ}
    {smaller larger : List ℕ} (sublist : smaller.Sublist larger)
    (ordered : larger.Pairwise (fun p q => label q ≤ label p)) :
    ∀ i (smallIndex : i < smaller.length) (largeIndex : i < larger.length),
      label smaller[i] ≤ label larger[i] := by
  induction sublist with
  | slnil => simp
  | @cons smaller larger p sublist ih =>
    intro i smallIndex largeIndex
    have inside : i < larger.length := smallIndex.trans_le sublist.length_le
    exact (ih (List.pairwise_cons.mp ordered).2 i smallIndex inside).trans
      (List.Pairwise.rel_getElem_of_lt largeIndex (Nat.succ_lt_succ inside) ordered (Nat.lt_succ_self i))
  | @cons_cons smaller larger p sublist ih =>
    intro i smallIndex largeIndex
    cases i with
    | zero => exact le_rfl
    | succ i =>
      exact ih (List.pairwise_cons.mp ordered).2 i (Nat.lt_of_succ_lt_succ smallIndex)
        (Nat.lt_of_succ_lt_succ largeIndex)

private theorem ordinaryRosserPassesFrom_rank_mono (parity : OrdinaryParity) (label : ℕ → ℝ)
    (level : ℝ) (larger : List ℕ) :
    ∀ (smaller : List ℕ) (lengthOrder : smaller.length ≤ larger.length),
      (∀ i (inside : i < smaller.length), label smaller[i] ≤
        label (getElem larger i (inside.trans_le lengthOrder))) →
      ∀ (position : ℕ) {smallSum largeSum : ℝ}, smallSum ≤ largeSum →
        ordinaryRosserPassesFrom parity label level position largeSum larger →
        ordinaryRosserPassesFrom parity label level position smallSum smaller := by
  induction larger with
  | nil =>
    intro smaller lengthOrder _ position smallSum largeSum _ _
    cases smaller with
    | nil => trivial
    | cons p tail => simp at lengthOrder
  | cons q largeTail ih =>
    intro smaller lengthOrder rankOrder position smallSum largeSum prefixOrder passing
    cases smaller with
    | nil => trivial
    | cons p smallTail =>
      have atHead : label p ≤ label q := rankOrder 0 (Nat.zero_lt_succ _)
      have tailLength : smallTail.length ≤ largeTail.length := Nat.le_of_succ_le_succ lengthOrder
      have tailRank (i : ℕ) (inside : i < smallTail.length) :
          label smallTail[i] ≤ label (getElem largeTail i (inside.trans_le tailLength)) :=
        rankOrder (i + 1) (Nat.succ_lt_succ inside)
      exact ⟨fun tested =>
        (add_le_add prefixOrder (mul_le_mul_of_nonneg_left atHead (by norm_num))).trans_lt
          (passing.1 tested),
        ih smallTail tailLength tailRank (position + 1) (add_le_add prefixOrder atHead) passing.2⟩

theorem ordinaryRosserPasses_of_sublist (parity : OrdinaryParity) (label : ℕ → ℝ)
    (level : ℝ) {smaller larger : List ℕ} (sublist : smaller.Sublist larger)
    (ordered : larger.Pairwise (fun p q => label q ≤ label p))
    (passes : ordinaryRosserPasses parity label level larger) :
    ordinaryRosserPasses parity label level smaller :=
  ordinaryRosserPassesFrom_rank_mono parity label level larger smaller sublist.length_le
    (fun i smallIndex => ordinary_sorted_sublist_label_le sublist ordered i smallIndex
      (smallIndex.trans_le sublist.length_le)) 1 le_rfl passes

private theorem ordinaryRosserPassesFrom_gate_lower (parity : OrdinaryParity) (label : ℕ → ℝ)
    (level lower : ℝ) (divisor : List ℕ) (lowerBound : ∀ p ∈ divisor, lower ≤ label p)
    (preceding : ℝ) (position i : ℕ) (inside : i < divisor.length)
    (tested : parity.tested (position + i))
    (passes : ordinaryRosserPassesFrom parity label level position preceding divisor) :
    preceding + ((i : ℝ) + 3) * lower < level := by
  induction divisor generalizing preceding position i with
  | nil => simp at inside
  | cons p tail ih =>
    have headLower := lowerBound p (by simp)
    cases i with
    | zero =>
      have result := passes.1 (by simpa only [Nat.add_zero] using tested)
      push_cast
      linarith only [headLower, result]
    | succ i =>
      have remaining := ih (fun q inTail => lowerBound q (List.mem_cons_of_mem _ inTail))
        (preceding + label p) (position + 1) i (Nat.lt_of_succ_lt_succ inside)
        (by simpa only [show (position + 1) + i = position + i.succ by omega] using tested) passes.2
      push_cast
      linarith only [headLower, remaining]

theorem ordinaryRosserPasses_pilotDegree (parity : OrdinaryParity) (label : ℕ → ℝ)
    {level : ℝ} (levelBound : level ≤ 19 / 40) {divisor : List ℕ}
    (lowerBound : ∀ p ∈ divisor, (49 / 1000 : ℝ) ≤ label p)
    (passes : ordinaryRosserPasses parity label level divisor) : divisor.length ≤ 8 := by
  by_contra! tooLong
  cases parity with
  | lower =>
    have gate := ordinaryRosserPassesFrom_gate_lower .lower label level (49 / 1000) divisor
      lowerBound 0 1 7 (by omega) (by norm_num [OrdinaryParity.tested]) passes
    norm_num at gate
    linarith only [gate, levelBound]
  | upper =>
    have gate := ordinaryRosserPassesFrom_gate_lower .upper label level (49 / 1000) divisor
      lowerBound 0 1 8 (by omega) (by norm_num [OrdinaryParity.tested]) passes
    norm_num at gate
    linarith only [gate, levelBound]

noncomputable def ordinaryAcceptedFamily (primes : Finset ℕ) (parity : OrdinaryParity)
    (label : ℕ → ℝ) (level : ℝ) : Finset (Finset ℕ) := by
  classical
  exact primes.powerset.filter (fun divisor => ordinaryRosserPasses parity label level (divisor.sort (· ≥ ·)))

theorem ordinaryAcceptedFamily_supported (primes : Finset ℕ) (parity : OrdinaryParity)
    (label : ℕ → ℝ) (level : ℝ) : ∀ divisor ∈ ordinaryAcceptedFamily primes parity label level,
      divisor ⊆ primes := by
  classical
  intro divisor member
  exact Finset.mem_powerset.mp (Finset.mem_filter.mp member).1

theorem ordinaryAcceptedFamily_downward (primes : Finset ℕ) (parity : OrdinaryParity)
    (label : ℕ → ℝ) (level : ℝ)
    (monotone : ∀ p ∈ primes, ∀ q ∈ primes, q ≤ p → label q ≤ label p) :
    ∀ divisor ∈ ordinaryAcceptedFamily primes parity label level,
      ∀ smaller ⊆ divisor, smaller ∈ ordinaryAcceptedFamily primes parity label level := by
  classical
  intro divisor member smaller subset
  have supported := ordinaryAcceptedFamily_supported primes parity label level divisor member
  have accepted := (Finset.mem_filter.mp member).2
  have subsetList : smaller.sort (· ≥ ·) ⊆ divisor.sort (· ≥ ·) := by
    intro p inSmaller
    exact (Finset.mem_sort _).2 (subset ((Finset.mem_sort _).1 inSmaller))
  have sublist : (smaller.sort (· ≥ ·)).Sublist (divisor.sort (· ≥ ·)) :=
    List.sublist_of_subperm_of_pairwise (List.subperm_of_subset (Finset.sort_nodup _ _) subsetList)
      (Finset.pairwise_sort _ _) (Finset.pairwise_sort _ _)
  have ordered : (divisor.sort (· ≥ ·)).Pairwise (fun p q => label q ≤ label p) :=
    (Finset.pairwise_sort divisor (· ≥ ·)).imp_of_mem (fun {p q} pMem qMem order =>
      monotone p (supported ((Finset.mem_sort _).1 pMem)) q (supported ((Finset.mem_sort _).1 qMem)) order)
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (subset.trans supported),
    ordinaryRosserPasses_of_sublist parity label level sublist ordered accepted⟩

theorem ordinaryAcceptedFamily_pilotDegree (primes : Finset ℕ) (parity : OrdinaryParity)
    (label : ℕ → ℝ) (level : ℝ) (levelBound : level ≤ 19 / 40)
    (lowerBound : ∀ p ∈ primes, (49 / 1000 : ℝ) ≤ label p) :
    ∀ divisor ∈ ordinaryAcceptedFamily primes parity label level, divisor.card ≤ 8 := by
  classical
  intro divisor member
  have supported := ordinaryAcceptedFamily_supported primes parity label level divisor member
  have accepted := (Finset.mem_filter.mp member).2
  rw [← Finset.length_sort (· ≥ ·)]
  exact ordinaryRosserPasses_pilotDegree parity label levelBound
    (fun p inSort => lowerBound p (supported ((Finset.mem_sort _).mp inSort))) accepted

#print axioms ordinaryAcceptedFamily_downward
#print axioms ordinaryAcceptedFamily_pilotDegree

end UnifiedSievePilot
