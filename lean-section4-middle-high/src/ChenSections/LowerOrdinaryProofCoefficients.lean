import ChenSections.LowerOrdinaryProofBlockData
import ChenSections.LowerOrdinaryProofFullRow
import ChenSections.LowerOrdinaryProofRowRemainder
import ChenSections.LowerRowProofColumns

/-! The true ordinary row charge bounded by exactly A/φ(q^j)+C+D log q
from the certified manuscript table. -/

namespace ChenSections.LowerOrdinaryProof
open LowerRowProof Manuscript
open scoped BigOperators Classical
noncomputable section

theorem coefficient_dominates_normalization (q : ℕ) {r : Row} (hr : r ∈ firstRows++squareRows)
    (hregular : r.sampled=false) :
    survivalProduct (headBlock r) * secondOrderCoefficient (tailSet r) ∅ realDensity /
        survivalProduct smallPrimes.toFinset / (q^r.j).totient +
      (6*(2:ℝ)^(headBlock r).card*survivalProduct (headBlock r) / survivalProduct smallPrimes.toFinset *
        Real.exp (-42.83/2)) * rowRemainder q r.j (headBlock r) (tailSet r) ≤
      r.coeff.A / (q^r.j).totient + r.coeff.C + r.coeff.D * Real.log q := by
  obtain ⟨hcard,hhead,htail,hh,ht,-⟩ := block_data hr
  have small_no_repeats : smallPrimes.Nodup := by decide
  have hpT (p : ℕ) (h : p ∈ tailBlock r.k r.m) : 2<p :=
    (all_small_prime_data p (ht (List.mem_toFinset.mpr h))).2.1
  have htriv : secondOrderCoefficient (tailSet r) ∅ realDensity = (trivialMass (tailBlock r.k r.m) : ℝ) := by
    apply Complex.ofReal_injective
    rw [quadratic_upper_to_real,tailSet,trivial_row_mass _ htail]
    norm_cast
  have hR := row_remainder_list q r.j (headBlock r) (tailBlock r.k r.m) htail hpT (row_sieve_data hr).2.2
  have hlogs : (∑ p ∈ headBlock r, Real.log p) = ((smallPrimes.take r.k).map (fun p : ℕ => Real.log (p : ℝ))).sum :=
    sum_of_nodup_list _ hhead _
  rw [hlogs] at hR
  have hhPos : 0 < (survival (smallPrimes.take r.k) : ℝ) := by
    rw [← survival_list _ hhead]
    exact survival_pos _ (fun p h => (all_small_prime_data p (hh h)).2.1)
  have hvPos : 0 < (survival smallPrimes : ℝ) := by
    rw [← survival_list _ small_no_repeats]
    exact survival_pos _ (fun p h => (all_small_prime_data p h).2.1)
  have hK : 0 ≤ (6*(2:ℝ)^r.k*(survival (smallPrimes.take r.k) : ℝ)/(survival smallPrimes : ℝ))*
      Real.exp (-42.83/2) := by positivity
  let L := tailBlock r.k r.m
  let headLogs := ((smallPrimes.take r.k).map (fun p : ℕ => Real.log (p : ℝ))).sum
  have hmax := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ)
    ((totalMass L : ℝ)*(-0.29+0.00001+(50/193)/2*headLogs)+(50/193)*logMoment L)) hK
  change rowRemainder q r.j (headBlock r) (tailSet r) = _ at hR
  rw [hcard,htriv,hR,survival_list _ small_no_repeats,show survivalProduct (headBlock r) =
    (survival (smallPrimes.take r.k) : ℝ) from survival_list _ hhead]
  simp only [Row.coeff,hregular,coefficients,headScale,outerZeroBase]
  push_cast
  dsimp only [L,headLogs] at hmax
  simp only [div_eq_mul_inv] at hmax ⊢
  ring_nf at hmax ⊢
  linarith only [hmax]

theorem regular_row_bound {N q : ℕ} (hN : 0 < N) (hlo : 42.83 ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ 43) (hq : q.Prime) (hlarge : 59 ≤ q)
    {r : Row} (hr : r ∈ firstRows++squareRows) (hregular : r.sampled=false)
    (hj : r.j=1 ∨ r.j=2) (hndiv : ¬q ∣ N)
    (hfull : fullOuterCharacterEstimate N q r.j (headBlock r ∩ LowerOrdinary.firstCellSievePrimes N)
      (tailSet r ∩ LowerOrdinary.firstCellSievePrimes N)) :
    siftedProgression N (q^r.j) ≤ ((N : ℝ)/6*lowerProduct N) *
      (weight r.j r.coeff (Real.log q)/q) + 15*(Real.log N/4) := by
  obtain ⟨-,hhead,htail,hh,ht,hd⟩ := block_data hr
  have hj' : 0 < r.j := by rcases hj with h|h <;> omega
  have hco : N.Coprime (q^r.j) := (Nat.coprime_pow_right_iff hj' _ _).mpr ((hq.coprime_iff_not_dvd.mpr hndiv).symm)
  have hA : LowerOrdinary.firstCellSievePrimes N ⊆ smallPrimes.toFinset := by
    rw [full_small_set]
    exact Finset.filter_subset ..
  have hsum : (∑ p ∈ tailSet r, realDensity p) ≤ 1 := by
    rw [tailSet,density_sum_list _ htail]
    exact_mod_cast (row_sieve_data hr).2.2.le
  have hu := normalized_full_row hN hlo hhi hq hlarge hj' hco smallPrimes.toFinset (headBlock r) (tailSet r)
    hA hh ht hd (fun p hp => (all_small_prime_data p hp).2.1) hsum (coprime_actual_row hq hlarge hj' N hr) hfull
  rw [weight_per_prime q hq r.j hj]
  exact hu.trans (add_le_add (mul_le_mul_of_nonneg_left (coefficient_dominates_normalization q hr hregular)
    (mul_nonneg (by positivity) (lowerProduct_pos N).le)) le_rfl)

end
end ChenSections.LowerOrdinaryProof
