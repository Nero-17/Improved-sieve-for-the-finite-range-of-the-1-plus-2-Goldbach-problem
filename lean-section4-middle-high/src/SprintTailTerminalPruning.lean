import SprintTailTerminalPhysical
import SprintOrdinaryAPErrorSum
import SprintTailOrdinarySquareGeometry

namespace UnifiedSievePilot

open Finset Real
open ChenSections.LowerSwitchedProofCharacters (modulus)
open scoped Classical

noncomputable section

/-- Changing the common input pruning of the physical AP error changes
only the smaller prime-power chains in that exact progression. -/
theorem sprintTailTerminal_APError_pruning {N divisor : ℕ} (positive : 0 < N) (even : Even N)
    (bases extra : Finset ℕ) (primes : ∀ p ∈ extra, p.Prime)
    (divisorHead : divisor.Coprime (∏ p ∈ ordinaryHeadPrimes, p)) :
    |ordinaryHeadAPError N divisor bases - ordinaryHeadAPError N divisor (bases ∪ extra)| ≤
      (extra.card : ℝ) * (log (N : ℝ) / 4) := by
  let source := (range N).filter (fun n => n.Coprime N ∧ (∀ p ∈ bases, ¬p ∣ n) ∧
    divisor ∣ N - n ∧ ∀ p ∈ ordinaryHeadPrimes, ¬p ∣ N → ¬p ∣ N - n)
  let retain (n : ℕ) := ∀ p ∈ extra, ¬p ∣ n
  let erased := source.filter (fun n => ¬retain n)
  have physical (chosen : Finset ℕ) :
      ordinaryPrunedHeadColumn N 1 divisor chosen =
        ordinaryAPPrincipal N divisor * ordinaryHeadVolume N + ordinaryHeadAPError N divisor chosen := by
    simpa only [one_mul] using ordinaryPrunedHeadColumn_eq_principal_APError even chosen
      (Nat.coprime_one_left divisor) (by simpa only [one_mul] using divisorHead)
  have root : ordinaryPrunedHeadColumn N 1 divisor bases = ∑ n ∈ source, ordinaryMangoldtWeight N n := by
    rw [ordinaryPrunedHeadColumn_eq_active_head even]
    simp only [one_dvd, true_and, source]
  have pruned : ordinaryPrunedHeadColumn N 1 divisor (bases ∪ extra) =
      ∑ n ∈ source.filter retain, ordinaryMangoldtWeight N n := by
    rw [ordinaryPrunedHeadColumn_eq_active_head even]
    apply sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [source, retain, mem_filter, one_dvd, true_and, mem_union, or_imp, forall_and]
    tauto
  have difference : ordinaryHeadAPError N divisor bases - ordinaryHeadAPError N divisor (bases ∪ extra) =
      ∑ n ∈ erased, ordinaryMangoldtWeight N n := by
    have split := sum_filter_add_sum_filter_not source retain (ordinaryMangoldtWeight N)
    change _ + (∑ n ∈ erased, ordinaryMangoldtWeight N n) = _ at split
    linarith only [physical bases, physical (bases ∪ extra), root, pruned, split]
  have inside (n : ℕ) (member : n ∈ erased) : n < N :=
    mem_range.mp (mem_filter.mp (mem_filter.mp member).1).1
  rw [difference, abs_of_nonneg (sum_nonneg fun n hn => ordinaryMangoldtWeight_nonneg (inside n hn))]
  have point (n : ℕ) (member : n ∈ erased) :
      ordinaryMangoldtWeight N n ≤ ∑ p ∈ extra, if p ∣ n then ordinaryMangoldtWeight N n else 0 := by
    have no := (mem_filter.mp member).2
    change ¬(∀ p ∈ extra, ¬p ∣ n) at no
    push Not at no
    obtain ⟨p, present, divides⟩ := no
    have nonnegative := ordinaryMangoldtWeight_nonneg (inside n member)
    simpa only [ite_eq_left divides] using (single_le_sum (s := extra)
      (f := fun p => if p ∣ n then ordinaryMangoldtWeight N n else 0)
      (fun q _ => by split <;> positivity) present)
  refine (sum_le_sum point).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ extra, log (N : ℝ) / 4 := by
      apply sum_le_sum
      intro p present
      rw [← sum_filter]
      exact sprintOrdinary_primePowerChain_mass positive (primes p present) erased
        (fun n h => (inside n h).le)
    _ = _ := by simp

theorem sprintTailTerminal_block_pruning {N : ℕ} (positive : 0 < N) (even : Even N)
    (bases extra fixed children : Finset ℕ) (primes : ∀ p ∈ extra, p.Prime)
    (divisorHead : (modulus fixed).Coprime (∏ p ∈ ordinaryHeadPrimes, p))
    (childrenHead : ∀ p ∈ children, (modulus (insert p fixed)).Coprime (∏ p ∈ ordinaryHeadPrimes, p)) :
    |sprintTailTerminalAPError N bases fixed children - sprintTailTerminalAPError N (bases ∪ extra) fixed children| ≤
      ((children.card : ℝ) + 1) * ((extra.card : ℝ) * (log (N : ℝ) / 4)) := by
  let diff (selected : Finset ℕ) :=
    ordinaryHeadAPError N (modulus selected) bases - ordinaryHeadAPError N (modulus selected) (bases ∪ extra)
  let charge := (extra.card : ℝ) * (log (N : ℝ) / 4)
  have root : |diff fixed| ≤ charge := sprintTailTerminal_APError_pruning positive even bases extra primes divisorHead
  have childrenBound : |∑ p ∈ children, diff (insert p fixed)| ≤ (children.card : ℝ) * charge := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => charge) fun p hp => ?_).trans_eq ?_)
    · exact sprintTailTerminal_APError_pruning positive even bases extra primes (childrenHead p hp)
    · simp
  have signed : sprintTailTerminalAPError N bases fixed children -
      sprintTailTerminalAPError N (bases ∪ extra) fixed children = diff fixed - ∑ p ∈ children, diff (insert p fixed) := by
    unfold sprintTailTerminalAPError diff
    rw [sum_sub_distrib]
    ring
  rw [signed, sub_eq_add_neg]
  have triangle := abs_add_le (diff fixed) (-(∑ p ∈ children, diff (insert p fixed)))
  rw [abs_neg] at triangle
  change _ ≤ ((children.card : ℝ) + 1) * charge
  exact (triangle.trans (add_le_add root childrenBound)).trans_eq (by ring)

theorem sprintTailTerminal_filter_inactive {N : ℕ} (bases fixed children : Finset ℕ)
    (primes : ∀ p ∈ children, p.Prime) :
    sprintTailTerminalAPError N bases fixed children =
      sprintTailTerminalAPError N bases fixed (children.filter (fun p => ¬p ∣ N)) := by
  unfold sprintTailTerminalAPError
  rw [sum_filter]
  congr 1
  apply sum_congr rfl
  intro p hp
  by_cases active : ¬p ∣ N
  · exact (if_pos active).symm
  have notCoprime : ¬N.Coprime (modulus (insert p fixed)) := by
    intro coprime
    have pCoprime := Nat.coprime_prod_right_iff.mp coprime p (mem_insert_self _ _)
    have pDivides : p ∣ N := by by_contra! contrary; exact active contrary
    have unit := Nat.dvd_gcd pDivides (dvd_refl p)
    rw [pCoprime.gcd_eq_one] at unit
    exact (primes p hp).not_dvd_one unit
  rw [ordinaryHeadAPError_zero_of_not_coprime notCoprime, if_neg active]

#print axioms sprintTailTerminal_APError_pruning
#print axioms sprintTailTerminal_block_pruning
#print axioms sprintTailTerminal_filter_inactive

end

end UnifiedSievePilot
