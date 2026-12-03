import ChenSections.UpperBranchProof
import ChenSections.UpperBranchRect

/-! Accounting for the three branches of the Chen weights using arithmetic
progression columns of the original primes and enlarged semiprime rectangles. -/
namespace ChenSections.UpperBranchWeights
open Real Finset UpperBranchProof UpperBranchRect UpperSupport UpperErrorProof
open scoped Classical

/-- A row represents the signed divisor coefficients for one branch. -/
structure DivisorRow where
  divisors : Finset ℕ
  coefficient : ℕ → ℝ

noncomputable def DivisorRow.mass (R : DivisorRow) : ℝ :=
  ∑ d ∈ R.divisors, R.coefficient d / (Nat.totient d:ℝ)

noncomputable def DivisorRow.value (R : DivisorRow) (m : ℕ) :=
  divisorWeight R.divisors R.coefficient (fun d => d ∣ m)

def DivisorRow.bounded (R : DivisorRow) : Prop := ∀ d ∈ R.divisors, |R.coefficient d| ≤ 1

noncomputable def outerPrimes (N : ℕ) (z y : ℝ) : Finset ℕ :=
  (mediumPrimes N z y).filter (fun q => ¬q ∣ N)

private theorem outer_sum (N : ℕ) (z y : ℝ) :
    (∑ q ∈ mediumPrimes N z y, (((ordinarySurvivors N z).filter (fun m => q ∣ m)).card:ℝ)) =
      ∑ q ∈ outerPrimes N z y, ((siftedProgression N q z).card:ℝ) := by
  classical
  simp_rw [←sifted_card]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro q hq hn
  have hprime := (Finset.mem_filter.mp hq).2.1
  have hdiv : q ∣ N := by by_contra h; exact hn (Finset.mem_filter.mpr ⟨hq,h⟩)
  simp [siftedProgression,progression_empty_of_prime_dvd hprime hdiv]

/-- For arbitrary valid sieve rows, the ordinary contribution exceeds
its centered mass up to a total of 3HB/2. The bound H counts all
distinct moduli qd of the outer subtraction. -/
theorem ordinary_difference (N H : ℕ) (z y B : ℝ) (R : DivisorRow) (T : ℕ → DivisorRow)
    (hb : 0 ≤ B) (hR : R.bounded) (hT : ∀ q ∈ outerPrimes N z y, (T q).bounded)
    (hRsup : ∀ d ∈ R.divisors, d ∈ Icc 1 H ∧ d.Coprime N)
    (hTsup : ∀ q ∈ outerPrimes N z y, ∀ d ∈ (T q).divisors,
      q*d ∈ Icc 1 H ∧ (q*d).Coprime N ∧ q.Coprime d ∧
      ∀ p, p.Prime → p ∣ d → (p:ℝ) < z)
    (hap : ∀ d ∈ Icc 1 H, d.Coprime N →
      |((progressionPrimes N d).card:ℝ) - ((ordinaryPrimes N).card:ℝ)/(Nat.totient d:ℝ)| ≤ B)
    (hlo : ∀ p ∈ ordinaryPrimes N, R.value (N-p) ≤
        if survives (sievePrimes N z) (N-p) then (1:ℝ) else 0)
    (hup : ∀ q ∈ outerPrimes N z y, ∀ p ∈ progressionPrimes N q,
      (if survives (sievePrimes N z) (N-p) then (1:ℝ) else 0) ≤ (T q).value (N-p)) :
    ((ordinaryPrimes N).card:ℝ)*R.mass -
      (∑ q ∈ outerPrimes N z y, (((ordinaryPrimes N).card:ℝ)/(q.totient:ℝ))*(T q).mass)/2 -
      (3/2)*(H:ℝ)*B ≤
      ((ordinarySurvivors N z).card:ℝ) -
      (∑ q ∈ mediumPrimes N z y, (((ordinarySurvivors N z).filter (fun m => q∣m)).card:ℝ))/2 := by
  have hlow := ordinary_sieve_lower N 1 z R.divisors R.coefficient B
    (fun _ _ => Nat.coprime_one_left _) hb hR
    (fun d hd => by simpa only [one_mul] using hap _ (hRsup _ hd).1 (hRsup _ hd).2)
    (by simpa only [progressionPrimes_one,DivisorRow.value] using hlo)
  rw [sifted_card] at hlow
  simp at hlow
  have hupper (q : ℕ) (hq : q ∈ outerPrimes N z y) :=
    ordinary_sieve_upper N q z (T q).divisors (T q).coefficient B
      (fun d hd => (hTsup q hq d hd).2.2.1) hb (hT _ hq)
      (fun d hd => hap _ (hTsup q hq d hd).1 (hTsup q hq d hd).2.1) (hup _ hq)
  have hcounts : (∑ q ∈ outerPrimes N z y,(T q).divisors.card) ≤ H :=
    count_distinct_outer_moduli _ _ H z
      (fun q hq => by
        obtain ⟨_,hp,hz,_⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
        exact ⟨hp,hz⟩)
      (fun q hq d hd => (hTsup q hq d hd).2.2.2)
      (fun q hq d hd => Finset.mem_Icc.mp (hTsup q hq d hd).1)
  have hcounts' := Nat.cast_le (α := ℝ) |>.mpr hcounts
  push_cast at hcounts'
  have hRcount : R.divisors.card ≤ H := by
    simpa [Nat.card_Icc] using Finset.card_le_card (show R.divisors ⊆ Icc 1 H from fun d hd => (hRsup _ hd).1)
  have hRcount' : (R.divisors.card:ℝ) ≤ H := by exact_mod_cast hRcount
  have hU := Finset.sum_le_sum hupper
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hU
  rw [outer_sum]
  unfold DivisorRow.mass
  linarith only [hlow, hU, mul_le_mul_of_nonneg_right hcounts' hb,
     mul_le_mul_of_nonneg_right hRcount' hb]

/-- Summing a pointwise upper row over actual rectangles and separating
its common density from the sums of absolute column discrepancies. -/
theorem switched_charge (N : ℕ) (z y : ℝ) (hz : 0 < z) (P : Finset ℕ) (R : DivisorRow)
    (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) < y ∧ ¬p∣N) (hR : R.bounded)
    (hpoint : ∀ i ∈ occupied N z y, ∀ v ∈ rectPairs N (blockStart z i) (blockEnd z y i) y,
      (if rectKeep N P v then (1:ℝ) else 0) ≤
        divisorWeight R.divisors R.coefficient (fun d => Nat.ModEq d (v.1*v.2) N)) :
    ((siftedSwitchedTriples N z y).card:ℝ) ≤
      R.mass * (∑ i ∈ occupied N z y, ((rectPairs N (blockStart z i) (blockEnd z y i) y).card:ℝ)) +
      ∑ i ∈ occupied N z y, ∑ d ∈ R.divisors,
        |((rectColumn N (blockStart z i) (blockEnd z y i) y d).card:ℝ) -
         ((rectPairs N (blockStart z i) (blockEnd z y i) y).card:ℝ)/(d.totient:ℝ)| := by
  classical
  have hcard := Nat.cast_le (α := ℝ) |>.mpr (switch_into_rectangles N hz P hP)
  push_cast at hcard
  apply hcard.trans
  rw [Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  let A := rectPairs N (blockStart z i) (blockEnd z y i) y
  let dtest := fun (v : ℕ × ℕ) d => Nat.ModEq d (v.1*v.2) N
  have hsum := Finset.sum_le_sum (hpoint i hi)
  have hcols := sum_of_divisor_columns A dtest R.divisors R.coefficient
  have hleft : (∑ v ∈ A, if rectKeep N P v then (1:ℝ) else 0) =
      ((rectSifted N (blockStart z i) (blockEnd z y i) y P).card:ℝ) := by
    rw [←Finset.sum_filter]; simp [rectSifted,A]
  rw [hleft,hcols] at hsum
  apply hsum.trans
  unfold DivisorRow.mass
  rw [Finset.sum_mul, ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  have hcol : column A dtest d = ((rectColumn N (blockStart z i) (blockEnd z y i) y d).card:ℝ) := by
    unfold column rectColumn A dtest
    congr 2
    ext v
    simp
  rw [←hcol]
  change _ ≤ R.coefficient d/(d.totient:ℝ)*A.card + |column A dtest d - (A.card:ℝ)/(d.totient:ℝ)|
  have h := mul_le_mul_of_nonneg_right (hR _ hd) (abs_nonneg (column A dtest d - (A.card:ℝ)/(d.totient:ℝ)))
  rw [←abs_mul,one_mul] at h
  have bound := (le_abs_self _).trans h
  calc
    _ = R.coefficient d/(d.totient:ℝ)*A.card +
        R.coefficient d*(column A dtest d - (A.card:ℝ)/(d.totient:ℝ)) := by ring
    _ ≤ _ := add_le_add le_rfl bound

end ChenSections.UpperBranchWeights

