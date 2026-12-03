import ChenSections.Manuscript
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ChenSections.UpperErrors

open scoped BigOperators

/-! Ordinary terms and switched rectangles in Section 3. -/

/-- A single joint in the telescoping majorant for the tail of the twin-prime product. -/
theorem reciprocal_square_step (b : ℝ) (hb : 0 < b) :
    1 / (b + 15)^2 ≤ 1 / (30*b) - 1 / (30*(b+30)) := by
  have h : 1 / (30*b) - 1 / (30*(b+30)) = 1 / (b*(b+30)) := by
    field_simp
    ring
  rw [h]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- Keep the last (negative) boundary term, so the proof works for every truncation. -/
theorem progression_tail (b : ℝ) (hb : 0 < b) (k : ℕ) :
    ∑ j ∈ Finset.range k, 1 / (b + 30 * (j : ℝ) + 15)^2 ≤
      1 / (30*b) - 1 / (30*(b + 30*(k : ℝ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hs := reciprocal_square_step (b + 30*(k : ℝ)) (by positivity)
    have h : b + 30*((k : ℝ)+1) = b + 30*(k : ℝ) + 30 := by ring
    rw [h]
    linarith

/-- Possible reduced residues of a prime above 59, using divisibility by 2, 3, 5. -/
theorem large_prime_residues {p : ℕ} (hp : Nat.Prime p) (h : 59 < p) :
    p % 30 ∈ ({1,7,11,13,17,19,23,29} : Finset ℕ) := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega
  have h3 : ¬ 3 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega
  have h5 : ¬ 5 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hm := Nat.mod_lt p (by decide : 0 < 30)
  interval_cases hres : p % 30 <;> omega

/-- Sum of inverse-square tails over all eight classes, including composites. -/
theorem eight_class_tail (k : ℕ) :
    ∑ r ∈ ({1,7,11,13,17,19,23,29} : Finset ℕ),
      ∑ j ∈ Finset.range k, 1 / ((44+(r : ℝ)) + 30*(j : ℝ) + 15)^2 <
      0.00462 := by
  calc
    _ ≤ ∑ r ∈ ({1,7,11,13,17,19,23,29} : Finset ℕ),
        1 / (30*(44+(r : ℝ))) := by
      apply Finset.sum_le_sum
      intro r _
      exact (progression_tail (44+(r : ℝ)) (by positivity) k).trans
        (sub_le_self _ (by positivity))
    _ < _ := by norm_num [Finset.sum_insert, Finset.sum_singleton]

/-- The actual tail for an arbitrary finite set of primes, with a uniform bound.
Dividing by 30 identifies the block and the residue and is injective above 59. -/
theorem prime_square_tail (s : Finset ℕ) (K : ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 59 < p ∧ p < K) :
    ∑ p ∈ s, 1 / ((p : ℝ)-1)^2 < 0.00462 := by
  let encode (p : ℕ) : ℕ × ℕ := (p % 30, p / 30 - 2)
  let residues : Finset ℕ := {1,7,11,13,17,19,23,29}
  let cost (i : ℕ × ℕ) : ℝ := 1 / ((44+(i.1 : ℝ)) + 30*(i.2 : ℝ) + 15)^2
  have decode (p : ℕ) (hp : 59 < p) :
      60 + (encode p).1 + 30*(encode p).2 = p := by
    simp only [encode]
    omega
  have majorize : ∑ p ∈ s, 1 / ((p : ℝ)-1)^2 ≤
      ∑ i ∈ residues ×ˢ Finset.range K, cost i := by
    apply Finset.sum_le_sum_of_injOn encode
    · intro p hp q hq he
      rw [← decode p (hs p hp).2.1, ← decode q (hs q hq).2.1, he]
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨p,hp,rfl⟩
      apply Finset.mem_product.mpr
      refine ⟨large_prime_residues (hs p hp).1 (hs p hp).2.1, Finset.mem_range.mpr ?_⟩
      change p/30 - 2 < K
      have := (hs p hp).2.2
      omega
    · intro p hp
      have h := congrArg (fun n : ℕ => (n : ℝ)) (decode p (hs p hp).2.1)
      push_cast at h
      have hc : ((44+((encode p).1 : ℝ)) + 30*((encode p).2 : ℝ) + 15) = (p : ℝ)-1 := by
        linarith
      simp only [cost, hc, le_refl]
    · intro i _ _
      dsimp [cost]
      positivity
  refine lt_of_le_of_lt majorize ?_
  rw [Finset.sum_product]
  exact eight_class_tail K

/-- The finite Euler product through 59, using the actual set of odd primes. -/
theorem first_sixteen_factors :
    (0.66234 : ℝ) <
      (([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59] : List ℕ).map
        (fun p => 1 - 1 / ((p : ℝ)-1)^2)).prod := by
  norm_num

/-- Finite product lower bound used before passing to the infinite product. -/
theorem product_loss_bound {ι : Type*} (s : Finset ι) (loss : ι → ℝ)
    (hl : ∀ i ∈ s, 0 ≤ loss i) (hu : ∀ i ∈ s, loss i ≤ 1) :
    1 - ∑ i ∈ s, loss i ≤ ∏ i ∈ s, (1 - loss i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hlo := hl i (Finset.mem_insert_self i s)
    have hup := hu i (Finset.mem_insert_self i s)
    have hsum : 0 ≤ ∑ j ∈ s, loss j :=
      Finset.sum_nonneg (fun j hj => hl j (Finset.mem_insert_of_mem hj))
    have hind := ih (fun j hj => hl j (Finset.mem_insert_of_mem hj))
      (fun j hj => hu j (Finset.mem_insert_of_mem hj))
    exact le_trans (by nlinarith [mul_nonneg hlo hsum])
      (mul_le_mul_of_nonneg_left hind (sub_nonneg.mpr hup))

theorem singular_series_numerical_margin :
    (0.74 : ℝ) < 2 * 0.66234 * (1-0.00462) / 1.78108 := by norm_num

private def smallPrimes : Finset ℕ :=
  (Finset.range 60).filter (fun p => 2 < p ∧ Nat.Prime p)

private noncomputable def twinFactor (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ)-1)^2

private lemma twinFactor_nonneg (p : ℕ) (hp : 2 < p) : 0 ≤ twinFactor p := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  unfold twinFactor
  apply sub_nonneg.mpr
  apply (div_le_one (sq_pos_of_pos (by linarith))).2
  nlinarith [sq_nonneg ((p:ℝ)-2)]

private lemma through_fifty_nine :
    (0.66234 : ℝ) < ∏ p ∈ smallPrimes, twinFactor p := by
  have h : smallPrimes = {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59} := by decide
  rw [h]
  norm_num [twinFactor, Finset.prod_insert, Finset.prod_singleton]

theorem odd_prime_partial_product (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ 2 < p) :
    (0.66234 : ℝ)*(1-0.00462) ≤ ∏ p ∈ s, (1 - 1/((p:ℝ)-1)^2) := by
  let small := s.filter (fun p => p ≤ 59)
  let large := s.filter (fun p => 59 < p)
  have hunion : small ∪ large = s := by
    ext p
    by_cases hp : p ≤ 59
    · simp [small, large, hp, not_lt.mpr hp]
    · simp [small, large, hp, lt_of_not_ge hp]
  have hdisj : Disjoint small large := Finset.disjoint_left.mpr (by
    intro p hp hq
    exact (not_lt_of_ge (Finset.mem_filter.mp hp).2) (Finset.mem_filter.mp hq).2)
  have hsmall : small ⊆ smallPrimes := by
    intro p hp
    obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (hs p hmem).2, (hs p hmem).1⟩
  have hsmallprod : 0.66234 ≤ ∏ p ∈ small, twinFactor p :=
    through_fifty_nine.le.trans (Finset.prod_le_prod_of_subset_of_le_one₀ hsmall
      (fun p hp => twinFactor_nonneg p (Finset.mem_filter.mp hp).2.1)
      (fun p _ _ => sub_le_self _ (by positivity)))
  have hsum := prime_square_tail large (s.sup id + 1) (by
    intro p hp
    obtain ⟨hmem, hlo⟩ := Finset.mem_filter.mp hp
    exact ⟨(hs p hmem).1, hlo, Nat.lt_succ_of_le (Finset.le_sup (f := id) hmem)⟩)
  have hlargeprod : 1-0.00462 ≤ ∏ p ∈ large, twinFactor p := by
    refine le_trans (sub_le_sub_left hsum.le 1) (product_loss_bound _ _
      (fun _ _ => by positivity) ?_)
    exact fun p hp => sub_nonneg.mp (twinFactor_nonneg p (hs p (Finset.mem_filter.mp hp).1).2)
  change _ ≤ ∏ p ∈ s, twinFactor p
  rw [← hunion, Finset.prod_union hdisj]
  exact mul_le_mul hsmallprod hlargeprod (by norm_num) (by linarith)

/-- A uniform lower bound for the same (convergent) infinite product as in U_N. -/
theorem odd_prime_product_lower :
    (0.66234 : ℝ)*(1-0.00462) ≤
      ∏' p : Manuscript.OddPrime, (1-1/(((p.val:ℝ)-1)^2)) := by
  apply ge_of_tendsto Manuscript.oddPrime_product_converges.hasProd
  apply Filter.Eventually.of_forall
  intro s
  have hs := odd_prime_partial_product (s.image Subtype.val) (by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.property)
  rwa [Finset.prod_image (fun p _ q _ he => Subtype.ext he)] at hs

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
/-- Evaluating one term of the decreasing harmonic upper sequence bounds Euler's constant.
The harmonic number is computed by the Lean kernel in rational arithmetic. -/
theorem euler_constant_upper : Real.eulerMascheroniConstant < 0.5775 := by
  have hr : harmonic 2048 < (82021 / 10000 : ℚ) := by decide +kernel
  have hh := (Rat.cast_lt (K := ℝ)).2 hr
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hh
  have hl : Real.log 2048 = 11*Real.log 2 := by
    rw [show (2048:ℝ) = 2^11 by norm_num, Real.log_pow]
    norm_num
  have hg := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 2048
  simp only [Real.eulerMascheroniSeq', OfNat.ofNat_ne_zero, ite_false, Nat.cast_ofNat] at hg
  linarith [Real.log_two_gt_d9]

theorem exp_neg_euler_constant_lower : 0.56125 < Real.exp (-Real.eulerMascheroniConstant) := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (0.4225 : ℝ)) 7
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at he
  have hmono := Real.exp_le_exp.mpr (show 0.4225 ≤ 1-Real.eulerMascheroniConstant by
    linarith [euler_constant_upper])
  rw [sub_eq_add_neg, Real.exp_add] at hmono
  by_contra! hn
  have hp := mul_le_mul_of_nonneg_left hn (Real.exp_pos 1).le
  linarith [Real.exp_one_lt_d9]

/-- Equation (tail-v), first bound, for the manuscript's actual singular series. -/
theorem singularSeries_gt (N : ℕ) : 0.74 < Manuscript.singularSeries N := by
  have hf : 1 ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p:ℝ)-1)/((p:ℝ)-2) := by
    apply Finset.one_le_prod₀
    intro p hp
    have h : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact (one_le_div (by linarith)).2 (by linarith)
  unfold Manuscript.singularSeries
  calc
    (0.74:ℝ) < 2*0.56125*(0.66234*(1-0.00462))*1 := by norm_num
    _ ≤ _ := by
      apply mul_le_mul _ hf (by norm_num) (mul_nonneg (by positivity) Manuscript.oddPrime_product_pos.le)
      apply mul_le_mul _ odd_prime_product_lower (by norm_num) (by positivity)
      linarith [exp_neg_euler_constant_lower]

/-- The coefficient from Bordignon–Starichkova, arXiv:2211.08844v1,
Lemma 3, as a function of the logarithm, with its negative term omitted. -/
noncomputable def qPlus (t : ℝ) : ℝ :=
  0.165 + 12.683/t + 254.980/t^2 + 2607.854/t^3 + 11605.056/t^4 +
    (1.314*t + 0.092*Real.log t + 60.883 + (8.250*Real.log t + 939.260)/t)
      / Real.exp (t/4)

/-- A rational envelope on the entire half-line, without differentiating qPlus. -/
theorem qPlus_envelope (t : ℝ) (ht : 400 ≤ t) :
    qPlus t ≤ 0.165 + 12.683/t + 254.980/t^2 + 2607.854/t^3
      + 11605.056/t^4 + 5184/t^2 := by
  have ht' : 0 < t := by linarith
  have hlog := Real.log_le_sub_one_of_pos ht'
  have hlast : (8.250*Real.log t + 939.260)/t ≤ 12 := by
    apply (div_le_iff₀ ht').2
    linarith
  have hnum : 1.314*t + 0.092*Real.log t + 60.883 + (8.250*Real.log t + 939.260)/t
      ≤ 3*t := by linarith
  have hpow : (t/12)^3 ≤ Real.exp (t/4) := by
    have h := Real.add_one_le_exp (t/12)
    have h' : t/12 ≤ Real.exp (t/12) := by linarith
    calc
      _ ≤ (Real.exp (t/12))^3 := by gcongr
      _ = Real.exp (t/4) := by
        rw [← Real.exp_nat_mul]
        norm_num
        ring_nf
  unfold qPlus
  apply add_le_add le_rfl
  calc
    _ ≤ (3*t) / Real.exp (t/4) := div_le_div_of_nonneg_right hnum (Real.exp_pos _).le
    _ ≤ (3*t) / (t/12)^3 := div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    _ = 5184 / t^2 := by field_simp; ring

/-- These uniform constants suffice for the two applications of the GRH progression
estimate. The estimate for primes in progressions itself is an external analytic input. -/
theorem qPlus_upper_range (t : ℝ) (ht : 4600 ≤ t) : qPlus t < 0.17 := by
  refine lt_of_le_of_lt (qPlus_envelope t (by linarith)) ?_
  calc
    _ ≤ (0.165 : ℝ) + 12.683/4600 + 254.980/4600^2 + 2607.854/4600^3
          + 11605.056/4600^4 + 5184/4600^2 := by gcongr
    _ < _ := by norm_num

theorem qPlus_switched_range (t : ℝ) (ht : 409.4 ≤ t) : qPlus t < 0.64 := by
  refine lt_of_le_of_lt (qPlus_envelope t (by linarith)) ?_
  calc
    _ ≤ (0.165 : ℝ) + 12.683/409.4 + 254.980/409.4^2 + 2607.854/409.4^3
          + 11605.056/409.4^4 + 5184/409.4^2 := by gcongr
    _ < _ := by norm_num

/-- The 0.195 coefficient, including the shift of center and the discarded primes. -/
theorem progression_coefficient (t : ℝ) (ht : 4600 ≤ t) :
    qPlus t + 1 / (16*Real.pi) + 2 * Real.exp (-t/2) / Real.log 2 < 0.195 := by
  have hp : 1 / (16*Real.pi) ≤ 1/(16*3) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  have hl : (0.5 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have he : 2301 ≤ Real.exp (t/2) := by linarith [Real.add_one_le_exp (t/2)]
  have hh : Real.exp (-t/2) ≤ (1:ℝ)/2301 := by
    rw [neg_div, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  have ha : 2 * Real.exp (-t/2) / Real.log 2 ≤ 2*(1/2301)/0.5 := by
    gcongr
  linarith [qPlus_upper_range t ht]

/-- Normalization of the progression bound for the lower branch and the half-weight branch.
The character estimate and the lower bound for U are explicit inputs. -/
theorem progression_budget (N L U : ℝ) (hN : 0 < N) (hL : 0 < L)
    (hU : 0.74 ≤ U) :
    (1 + 1/2) * (Real.sqrt N / (L^3 * Real.sqrt L)) *
        (0.195 * Real.sqrt N * L) / (U*N/L^2) ≤
      0.2925 / (0.74 * Real.sqrt L) := by
  have hU' : 0 < U := by linarith
  have hsL := Real.sqrt_pos.2 hL
  have h : (1 + 1/2) * (Real.sqrt N / (L^3 * Real.sqrt L)) *
        (0.195 * Real.sqrt N * L) / (U*N/L^2) = 0.2925 / (U * Real.sqrt L) := by
    field_simp [ne_of_gt hN, ne_of_gt hL, ne_of_gt hU', ne_of_gt hsL]
    ring_nf
    rw [Real.sq_sqrt hN.le]
  rw [h]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_right hU hsL.le)

/-- The square-root estimate for a dyadic block of primitive conductors.
This is the algebraic step after the multiplicative large sieve. -/
theorem dyadic_large_sieve_bound (X Y R : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hR : 0 < R) :
    Real.sqrt ((X+12*R^2)*(Y+12*R^2)*(X*Y)) / R ≤
      12*R*Real.sqrt (X*Y) + Real.sqrt 12*(Real.sqrt X+Real.sqrt Y)*Real.sqrt (X*Y)
        + X*Y/R := by
  have sqrtBound (u : ℝ) (hu : 0 ≤ u) :
      Real.sqrt (u+12*R^2) ≤ Real.sqrt u + Real.sqrt 12*R := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith only [Real.sq_sqrt hu, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12),
          mul_nonneg (mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg 12)) hR.le,
          congrArg (fun t : ℝ => t*R^2) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12))]
  have hxy : Real.sqrt X * Real.sqrt Y = Real.sqrt (X*Y) := (Real.sqrt_mul hX Y).symm
  rw [Real.sqrt_mul (by positivity : 0 ≤ (X+12*R^2)*(Y+12*R^2)),
      Real.sqrt_mul (by positivity : 0 ≤ X+12*R^2)]
  apply (div_le_iff₀ hR).2
  calc
    _ ≤ (Real.sqrt X + Real.sqrt 12*R)*(Real.sqrt Y + Real.sqrt 12*R)*Real.sqrt (X*Y) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (sqrtBound X hX) (sqrtBound Y hY) (Real.sqrt_nonneg _)
          (by positivity)) (Real.sqrt_nonneg _)
    _ = (Real.sqrt X * Real.sqrt Y)*Real.sqrt (X*Y)
          + Real.sqrt 12*(Real.sqrt X+Real.sqrt Y)*Real.sqrt (X*Y)*R
          + (Real.sqrt 12)^2*R^2*Real.sqrt (X*Y) := by ring
    _ = _ := by
      rw [hxy, ← sq, Real.sq_sqrt (mul_nonneg hX hY),
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12)]
      field_simp
      ring

end ChenSections.UpperErrors
