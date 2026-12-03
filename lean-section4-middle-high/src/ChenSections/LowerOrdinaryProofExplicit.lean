import ChenSections.LowerOrdinaryProofLower
import ChenSections.LowerOrdinaryProofPruning
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! The input to the ordinary lower sieve in terms of the full, unpruned
quadratic character sum, with the error from removing prime chains proved
uniformly on the first interval. -/

namespace ChenSections.LowerOrdinaryProof

open LowerArithmetic Manuscript PrimitiveCharacters
open scoped BigOperators Classical
noncomputable section

def fullColumn (N f : ℕ) (χ : DirichletCharacter ℂ f) : ℂ :=
  ∑ n ∈ Finset.range N, (mangoldtWeight N n : ℂ) * χ (n : ZMod f)

def pruningRoots (N : ℕ) : Finset ℕ := N.primeFactors ∪ LowerOrdinary.firstCellSievePrimes N

theorem prunedInputs_eq (N : ℕ) (hN : N ≠ 0) : prunedInputs N =
    (Finset.range N).filter (fun n => ∀ p ∈ pruningRoots N, ¬p ∣ n) := by
  classical
  ext n
  simp only [prunedInputs,Finset.mem_filter]
  constructor
  · rintro ⟨hn,hcop,hsmall⟩
    refine ⟨hn,?_⟩
    intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · intro hd
      have h := Nat.dvd_gcd hd (Nat.mem_primeFactors.mp hp).2.1
      rw [hcop.gcd_eq_one] at h
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one h
    · exact hsmall p hp
  · rintro ⟨hn,hroots⟩
    refine ⟨hn,?_,fun p hp => hroots p (Finset.mem_union_right _ hp)⟩
    by_contra hcop
    have hg : n.gcd N ≠ 1 := hcop
    have hprime := Nat.minFac_prime hg
    have hd := Nat.minFac_dvd (n.gcd N)
    exact hroots _ (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
      ⟨hprime, hd.trans (Nat.gcd_dvd_right ..),hN⟩)) (hd.trans (Nat.gcd_dvd_left ..))

theorem card_primeFactors_log_two (N : ℕ) (hN : N ≠ 0) :
    (N.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log N := by
  have hd : 2^N.primeFactors.card ≤ N := by
    calc
      _ = ∏ _p ∈ N.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, p := Finset.prod_le_prod (fun p h => (Nat.prime_of_mem_primeFactors h).two_le)
      _ ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N)
  have h := Real.log_le_log (by positivity : (0 : ℝ) < 2^N.primeFactors.card)
    (by exact_mod_cast hd : (2 : ℝ)^N.primeFactors.card ≤ N)
  simpa [Real.log_pow] using h

private theorem number_of_pruning_roots {N : ℕ} (hN : N ≠ 0) (hlog : Real.log (N : ℝ) ≤ 43) :
    (pruningRoots N).card ≤ 101 := by
  have hsmall : (LowerOrdinary.firstCellSievePrimes N).card ≤ 15 := by
    unfold LowerOrdinary.firstCellSievePrimes
    refine (Finset.card_le_card (Finset.filter_subset ..)).trans ?_
    rw [LowerOrdinary.small_odd_prime_list]
    decide
  have hNfac := card_primeFactors_log_two N hN
  have h' := mul_le_mul_of_nonneg_left (show (0.5 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (Nat.cast_nonneg N.primeFactors.card)
  have : N.primeFactors.card ≤ 86 := by exact_mod_cast (show (N.primeFactors.card : ℝ) ≤ 86 by linarith)
  have h := Finset.card_union_le N.primeFactors (LowerOrdinary.firstCellSievePrimes N)
  unfold pruningRoots
  omega

/-- The loss comparing a single full quadratic character column with its
actual pruned version. This also applies to imprimitive characters. -/
theorem character_pruning_cost {N f : ℕ} [NeZero f] (hN : 0 < N)
    (hlog : Real.log (N : ℝ) ≤ 43) (χ : DirichletCharacter ℂ f) :
    ‖fullColumn N f χ - ∑ n ∈ prunedInputs N, (mangoldtWeight N n : ℂ) * χ (n : ZMod f)‖ ≤ 1086 := by
  classical
  let column (n : ℕ) := (mangoldtWeight N n : ℂ) * χ (n : ZMod f)
  let discarded := (Finset.range N).filter (fun n => ¬∀ p ∈ pruningRoots N, ¬p ∣ n)
  have hdiscard (n : ℕ) (hn : n ∈ discarded) : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
  have hweight (n : ℕ) (hn : n ∈ discarded) : ‖column n‖ ≤ mangoldtWeight N n := by
    dsimp [column]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mangoldtWeight_nonneg (hdiscard n hn))]
    exact mul_le_of_le_one_right (mangoldtWeight_nonneg (hdiscard n hn)) (χ.norm_le_one _)
  have hr := restore_small_prime_chains hN discarded (pruningRoots N) (fun n => ‖column n‖) hdiscard
    (fun p hp => by rcases Finset.mem_union.mp hp with hp|hp
                    exact Nat.prime_of_mem_primeFactors hp
                    exact (LowerOrdinary.mem_firstCellSievePrimes.mp hp).1) hweight
  have he : discarded.filter (fun n => ∀ p ∈ pruningRoots N, ¬p ∣ n) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hd,hclean⟩ := Finset.mem_filter.mp hn
    exact (Finset.mem_filter.mp hd).2 hclean
  rw [he,Finset.sum_empty,zero_add] at hr
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.range N)
    (fun n => ∀ p ∈ pruningRoots N, ¬p ∣ n) column
  rw [← prunedInputs_eq N hN.ne'] at hpart
  change (∑ n ∈ prunedInputs N, column n) + (∑ n ∈ discarded, column n) = fullColumn N f χ at hpart
  change ‖fullColumn N f χ - ∑ n ∈ prunedInputs N, column n‖ ≤ _
  rw [← hpart,add_sub_cancel_left]
  have hcard : ((pruningRoots N).card : ℝ) ≤ 101 := by exact_mod_cast number_of_pruning_roots hN.ne' hlog
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  calc
    _ ≤ ∑ n ∈ discarded, ‖column n‖ := norm_sum_le _ _
    _ ≤ _ := hr
    _ ≤ 101*(43/4 : ℝ) := mul_le_mul hcard (by linarith) (by positivity) (by norm_num)
    _ ≤ _ := by norm_num

/-- The only analytic estimate used here is an individual full quadratic
primitive-character estimate, before discarding any primes or applying the
ordinary sieve. The two units in its error cover the elementary residues. -/
theorem lower_sieve_of_full_quadratic_explicit_formula (N : ℕ) (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 43)
    (hexplicit : ∀ S ∈ (LowerOrdinary.firstCellSievePrimes N).powerset,
      ∀ χ ∈ primitiveFamily (headLevel S),
        ‖fullColumn N (headLevel S) χ - (if S = ∅ then (N : ℂ)/6 else 0)‖ ≤
          Real.sqrt N * ((50/193)*Real.log (headLevel S) - 1/16 + (if S = ∅ then 0.6 else 0)) + 2) :
    0.99944 * (((N : ℝ)/6)*lowerProduct N) < siftedProgression N 1 := by
  classical
  apply lower_sieve_of_individual_character_bounds N hN hlo
  intro S hS χ hχ
  have hsub := Finset.mem_powerset.mp hS
  have hsquare := squarefree_prime_product S (fun p hp => (LowerOrdinary.mem_firstCellSievePrimes.mp (hsub hp)).1)
  let : NeZero (headLevel S) := ⟨hsquare.ne_zero⟩
  let main : ℂ := if S = ∅ then (N : ℂ)/6 else 0
  let pruned := ∑ n ∈ prunedInputs N, (mangoldtWeight N n : ℂ)*χ (n : ZMod (headLevel S))
  have hphase : star (χ ((N : ℤ) : ZMod (headLevel S))) * main = main := by
    by_cases he : S = ∅
    · subst S
      have hunit : ((N : ℤ) : ZMod (headLevel ∅)) = 1 := by
        change ((N : ℤ) : ZMod 1) = 1
        exact Subsingleton.elim _ _
      rw [hunit, map_one, star_one, one_mul]
    · simp [main,he]
  have hcenter : centeredColumn N S χ = star (χ ((N : ℤ) : ZMod (headLevel S)))*(pruned-main) := by
    rw [mul_sub, hphase]
    rfl
  have hg := character_pruning_cost (f := headLevel S) hN hhi χ
  have hcmp : ‖pruned - fullColumn N (headLevel S) χ‖ ≤ 1086 := by rwa [norm_sub_rev]
  have h1 : ‖pruned-main‖ ≤ 1086 + (Real.sqrt N *
      ((50/193)*Real.log (headLevel S)-1/16+(if S = ∅ then 0.6 else 0))+2) :=
    (show ‖pruned-main‖ ≤ ‖pruned-fullColumn N (headLevel S) χ‖ +
        ‖fullColumn N (headLevel S) χ-main‖ by
      simpa only [dist_eq_norm] using dist_triangle pruned (fullColumn N (headLevel S) χ) main).trans
      (add_le_add hcmp (hexplicit S hS χ hχ))
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hrec : 1 / Real.sqrt (N : ℝ) < 0.000000000502 := by
    calc
      _ = Real.exp (-(Real.log N / 2)) := by rw [Real.exp_neg,Real.exp_half,Real.exp_log hNr,one_div]
      _ ≤ Real.exp ((-42.83 : ℝ)/2) := Real.exp_le_exp.mpr (by linarith)
      _ < _ := LowerOrdinary.exp_negative_half_bound
  have hs := (div_lt_iff₀ (Real.sqrt_pos.mpr hNr)).1 hrec
  rw [hcenter,norm_mul,norm_star]
  apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
  apply h1.trans
  by_cases hempty : S = ∅ <;> simp only [lowerErrorFactor,hempty,ite_true,ite_false] <;> nlinarith

end
end ChenSections.LowerOrdinaryProof
