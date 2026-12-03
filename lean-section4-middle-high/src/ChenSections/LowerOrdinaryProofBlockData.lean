import ChenSections.LowerOrdinaryProofRowChoice
import ChenSections.LowerOrdinaryProofListWeights
import ChenSections.LowerOrdinaryProofNormalization

/-! Exact finite data for selecting the small-prime head and second
Bonferroni block in every certified ordinary row. -/

namespace ChenSections.LowerOrdinaryProof
open LowerRowProof
open scoped BigOperators Classical
noncomputable section

def headBlock (r : Row) : Finset ℕ := (smallPrimes.take r.k).toFinset
def tailSet (r : Row) : Finset ℕ := (tailBlock r.k r.m).toFinset

theorem full_small_set :
    smallPrimes.toFinset = (Finset.range 59).filter (fun q => q.Prime ∧ 3 ≤ q) := by
  rw [LowerOrdinary.small_odd_prime_list]
  decide

theorem all_small_prime_data (p : ℕ) (hp : p ∈ smallPrimes.toFinset) :
    p.Prime ∧ 2<p ∧ p<59 := by
  rw [full_small_set] at hp
  obtain ⟨hlim,hprime,h3⟩ := Finset.mem_filter.mp hp
  exact ⟨hprime,h3,Finset.mem_range.mp hlim⟩

theorem survival_list (L : List ℕ) (hL : L.Nodup) :
    survivalProduct L.toFinset = (survival L : ℝ) := by
  induction L with
  | nil => simp [survivalProduct,survival]
  | cons p L ih =>
    have hn := List.nodup_cons.mp hL
    have hp : p ∉ L.toFinset := by simpa using hn.1
    have he := ih hn.2
    unfold survivalProduct at he ⊢
    simp only [List.toFinset_cons,Finset.prod_insert hp,he]
    unfold survival
    simp only [List.map_cons,List.prod_cons,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,real_density_cast]
    rfl

def validBlocks (r : Row) : Bool :=
  decide ((headBlock r).card=r.k ∧ (smallPrimes.take r.k).Nodup ∧ (tailBlock r.k r.m).Nodup ∧
    headBlock r ⊆ smallPrimes.toFinset ∧ tailSet r ⊆ smallPrimes.toFinset ∧ Disjoint (headBlock r) (tailSet r))

theorem certified_blocks : (firstRows++squareRows).all validBlocks=true := by decide +kernel

theorem block_data {r : Row} (hr : r ∈ firstRows++squareRows) :
    (headBlock r).card=r.k ∧ (smallPrimes.take r.k).Nodup ∧ (tailBlock r.k r.m).Nodup ∧
    headBlock r ⊆ smallPrimes.toFinset ∧ tailSet r ⊆ smallPrimes.toFinset ∧ Disjoint (headBlock r) (tailSet r) := by
  simpa only [validBlocks,decide_eq_true_eq] using List.all_eq_true.mp certified_blocks r hr

theorem coprime_actual_row {q j : ℕ} (hq : q.Prime) (hlarge : 59 ≤ q) (hj : 0<j)
    (N : ℕ) {r : Row} (hr : r ∈ firstRows++squareRows) :
    (q^j).Coprime (∏ p ∈ (headBlock r ∩ LowerOrdinary.firstCellSievePrimes N) ∪
      (tailSet r ∩ LowerOrdinary.firstCellSievePrimes N), p) := by
  obtain ⟨_,_,_,hh,ht,_⟩ := block_data hr
  apply Nat.coprime_prod_right_iff.mpr
  intro p h
  have hm : p ∈ smallPrimes.toFinset := by
    rcases Finset.mem_union.mp h with h|h
    · exact hh (Finset.mem_inter.mp h).1
    · exact ht (Finset.mem_inter.mp h).1
  have hp := all_small_prime_data p hm
  exact (Nat.coprime_pow_left_iff hj _ _).mpr ((Nat.coprime_primes hq hp.1).mpr (by omega))

theorem density_sum_list (L : List ℕ) (hn : L.Nodup) :
    (∑ p ∈ L.toFinset, realDensity p) = (blockDensity L : ℝ) := by
  have h := congrArg (fun z : ℚ => (z : ℝ)) (sum_of_nodup_list L hn density)
  unfold blockDensity
  push_cast at h ⊢
  simpa only [real_density_cast] using h

end
end ChenSections.LowerOrdinaryProof
