import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arithmetic objects and exact targets in Propositions first-paper and tail,
Overleaf revision 4bd2d5e98da81f4f1af288e0dd508aaaca287f93. -/

namespace ChenSections.Manuscript

open scoped BigOperators Classical
noncomputable section

def countedPrimes (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun p => p.Prime ∧ 2 ≤ N - p ∧
    Squarefree (N - p) ∧ (N - p).primeFactorsList.length ≤ 2

def lowerWeight (N : ℕ) : ℝ :=
  ∑ p ∈ (countedPrimes N).filter (fun p => p.Coprime N),
    Real.log (p : ℝ) * (p / (N : ℝ)) * (1 - p / (N : ℝ))

def lowerProduct (N : ℕ) : ℝ :=
  ∏ p ∈ ((Finset.range (⌊Real.exp (65 / 16 : ℝ)⌋₊ + 1)).filter
    (fun p => p.Prime ∧ 2 < p ∧ ¬ p ∣ N)), (1 - 1 / ((p : ℝ) - 1))

abbrev OddPrime := {p : ℕ // p.Prime ∧ 2 < p}

def singularSeries (N : ℕ) : ℝ :=
  2 * Real.exp (-Real.eulerMascheroniConstant) *
    (∏' p : OddPrime, (1 - 1 / (((p.val : ℝ) - 1) ^ 2))) *
    ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def LowerProposition : Prop :=
  ∀ N : ℕ, Even N → 42.83 ≤ Real.log N → Real.log N ≤ 43 →
    0.008 * ((N : ℝ) / 6) * lowerProduct N < lowerWeight N

def UpperProposition : Prop :=
  ∀ N : ℕ, Even N → 4600 ≤ Real.log N →
    0.0059 * singularSeries N * N / (Real.log N)^2 < (countedPrimes N).card

theorem lowerProduct_pos (N : ℕ) : 0 < lowerProduct N := by
  apply Finset.prod_pos
  intro p hp
  have hp' : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
  apply sub_pos.mpr
  exact (div_lt_one (by linarith)).mpr (by linarith)

theorem oddPrime_square_losses_summable :
    Summable (fun p : OddPrime => 1 / (((p.val : ℝ) - 1) ^ 2)) := by
  have hi : Function.Injective (fun p : OddPrime => p.val - 1) := by
    intro p q h
    apply Subtype.ext
    have hp := p.property.2
    have hq := q.property.2
    change p.val - 1 = q.val - 1 at h
    omega
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective hi
  exact hs.congr (fun p => by
    have hp : 1 ≤ p.val := by have := p.property.2; omega
    simp [Nat.cast_sub hp])

private theorem oddPrime_factor_pos (p : OddPrime) :
    0 < (1 - 1 / (((p.val : ℝ) - 1) ^ 2)) := by
  have hp : (2 : ℝ) < p.val := by exact_mod_cast p.property.2
  apply sub_pos.mpr
  apply (div_lt_one (sq_pos_of_pos (by linarith))).mpr
  nlinarith [sq_nonneg ((p.val : ℝ) - 2)]

theorem oddPrime_product_converges :
    Multipliable (fun p : OddPrime => 1 - 1 / (((p.val : ℝ) - 1) ^ 2)) := by
  apply multipliable_one_sub_of_summable
  exact oddPrime_square_losses_summable.congr (fun p => (Real.norm_of_nonneg (by positivity)).symm)

theorem oddPrime_product_pos : 0 < ∏' p : OddPrime, (1 - 1 / (((p.val : ℝ) - 1) ^ 2)) := by
  have ha := tprod_one_add_ne_zero_of_summable
    (f := fun p : OddPrime => -(1 / (((p.val : ℝ) - 1) ^ 2)))
    (fun p => by simpa only [← sub_eq_add_neg] using (oddPrime_factor_pos p).ne')
    (oddPrime_square_losses_summable.congr (fun p => by
      rw [norm_neg, Real.norm_of_nonneg (by positivity)]))
  apply lt_of_le_of_ne (tprod_nonneg (fun p => (oddPrime_factor_pos p).le))
  simpa only [← sub_eq_add_neg, ne_eq, eq_comm] using ha

theorem singularSeries_pos (N : ℕ) : 0 < singularSeries N := by
  unfold singularSeries
  apply mul_pos (mul_pos (by positivity) oddPrime_product_pos)
  apply Finset.prod_pos
  intro p hp
  have hp' : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact div_pos (by linarith) (by linarith)

theorem singularSeries_nonneg (N : ℕ) : 0 ≤ singularSeries N := by
  exact (singularSeries_pos N).le

/-- The at-most-two count retains multiplicity and the semiprime factors are distinct. -/
theorem prime_or_distinct_semiprime {m : ℕ} (hm : 2 ≤ m) (hs : Squarefree m)
    (hΩ : m.primeFactorsList.length ≤ 2) :
    m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q * r := by
  have hprod := Nat.prod_primeFactorsList (n := m) (by omega)
  have hnodup := hs.nodup_primeFactorsList
  have hall : ∀ p ∈ m.primeFactorsList, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactorsList hp
  generalize he : m.primeFactorsList = l at hprod hnodup hall hΩ
  cases l with
  | nil => simp at hprod; omega
  | cons q rest =>
    cases rest with
    | nil =>
      have hq := hall q (by simp)
      simp at hprod
      exact Or.inl (hprod ▸ hq)
    | cons r rest =>
      cases rest with
      | nil =>
        right
        refine ⟨q, r, hall q (by simp), hall r (by simp), ?_, ?_⟩
        · simpa using hnodup
        · simpa using hprod.symm
      | cons t tail => simp at hΩ

def HasRepresentation (N : ℕ) : Prop :=
  ∃ p m : ℕ, N = p + m ∧ p.Prime ∧
    (m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q * r)

theorem representation_of_mem {N p : ℕ} (hp : p ∈ countedPrimes N) : HasRepresentation N := by
  obtain ⟨hle, hprime, htwo, hsq, hlen⟩ := Finset.mem_filter.mp hp
  have hlt := Finset.mem_range.mp hle
  exact ⟨p, N - p, by omega, hprime, prime_or_distinct_semiprime htwo hsq hlen⟩

/-- The prime weights in the lower range are bounded by log N/4 individually. -/
theorem lowerWeight_le_count (N : ℕ) (hN : 1 < N) :
    lowerWeight N ≤ ((countedPrimes N).filter (fun p => p.Coprime N)).card * (Real.log N / 4) := by
  have hnR : (1 : ℝ) < N := by exact_mod_cast hN
  have hnpos : (0 : ℝ) < N := by linarith
  have hlog := Real.log_nonneg hnR.le
  unfold lowerWeight
  calc
    _ ≤ ∑ _p ∈ (countedPrimes N).filter (fun p => p.Coprime N), Real.log N / 4 := by
      apply Finset.sum_le_sum
      intro p hp
      have hm := (Finset.mem_filter.mp hp).1
      obtain ⟨hl, hprime, _⟩ := Finset.mem_filter.mp hm
      have hlt : (p : ℝ) < N := by exact_mod_cast (Finset.mem_range.mp hl)
      have hpos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      have hdiv : (p : ℝ) / N ≤ 1 := (div_le_one hnpos).mpr hlt.le
      have hquad : 0 ≤ ((p : ℝ) / N) * (1 - p / (N : ℝ)) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hdiv)
      have hmax : ((p : ℝ) / N) * (1 - p / (N : ℝ)) ≤ 1/4 := by
        nlinarith [sq_nonneg ((p : ℝ) / N - 1/2)]
      calc
        _ = Real.log p * (((p : ℝ) / N) * (1 - p / (N : ℝ))) := by ring
        _ ≤ Real.log N * (((p : ℝ) / N) * (1 - p / (N : ℝ))) :=
          mul_le_mul_of_nonneg_right (Real.log_le_log hpos hlt.le) hquad
        _ ≤ Real.log N * (1/4) := mul_le_mul_of_nonneg_left hmax hlog
        _ = _ := by ring
    _ = _ := by simp

theorem count_of_lower (h : LowerProposition) (N : ℕ) (he : Even N)
    (hlo : 42.83 ≤ Real.log N) (hhi : Real.log N ≤ 43) :
    0.032 * ((N : ℝ) / 6) * lowerProduct N / Real.log N <
      ((countedPrimes N).filter (fun p => p.Coprime N)).card := by
  have hN : 1 < N := by
    by_contra! hc
    interval_cases N <;> norm_num at hlo
  have hbound := lt_of_lt_of_le (h N he hlo hhi) (lowerWeight_le_count N hN)
  apply (div_lt_iff₀ (by linarith : 0 < Real.log N)).mpr
  linarith

theorem representation_of_lower (h : LowerProposition) (N : ℕ) (he : Even N)
    (hlo : 42.83 ≤ Real.log N) (hhi : Real.log N ≤ 43) : HasRepresentation N := by
  have hweight := h N he hlo hhi
  have hn : (0 : ℝ) ≤ 0.008 * ((N : ℝ) / 6) * lowerProduct N :=
    mul_nonneg (by positivity) (lowerProduct_pos N).le
  by_contra hnorep
  have hempty : countedPrimes N = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun _ hp => hnorep (representation_of_mem hp))
  simp [lowerWeight, hempty] at hweight
  linarith

theorem representation_of_upper (h : UpperProposition) (N : ℕ) (he : Even N)
    (hlo : 4600 ≤ Real.log N) : HasRepresentation N := by
  have hc := h N he hlo
  have hn : 0 ≤ 0.0059 * singularSeries N * N / (Real.log N)^2 := by
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (singularSeries_nonneg N))
      (Nat.cast_nonneg _)) (sq_nonneg _)
  have hcard : 0 < (countedPrimes N).card := by exact_mod_cast lt_of_le_of_lt hn hc
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
  exact representation_of_mem hp

end
end ChenSections.Manuscript
