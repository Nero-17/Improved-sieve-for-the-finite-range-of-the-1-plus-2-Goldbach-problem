import ChenSections.LowerArithmetic
import ChenSections.LowerSwitch
import ChenSections.LowerOrdinary
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The finite switched sequence of §2. Every prime in a sharp triple is charged
against both orders of its two distinct large factors. The enlarged sum uses
the actual two windows and the prime divisibility weights of the manuscript. -/

namespace ChenSections.LowerSwitchedProof

open LowerArithmetic LowerCounting LowerSwitch Manuscript
open scoped BigOperators Classical
noncomputable section

abbrev Triple := ℕ × ℕ × ℕ

def product (t : Triple) : ℕ := t.1 * t.2.1 * t.2.2

def shortLeft (q : ℕ) : ℝ := if Real.log q ≤ 9 then 65/16 else 9

def longWindow (left u : ℝ) : ℝ :=
  max 0 (min 1 (min ((u - (243/16-0.1)) / 0.1) ((43-left-243/16+0.1)+1-u)))

theorem window_on_plateau {left u : ℝ} (hlo : 243/16 ≤ u) (hhi : u ≤ 43-left-243/16+0.1) :
    longWindow left u = 1 := by
  have h₁ : 1 ≤ (u - (243/16-0.1)) / 0.1 := (le_div_iff₀ (by norm_num)).mpr (by linarith)
  have h₂ : 1 ≤ (43-left-243/16+0.1)+1-u := by linarith
  simp [longWindow, min_eq_left (le_min h₁ h₂)]

def headPrimes : Finset ℕ := {3,5,7}
def tailPrimes : Finset ℕ := {11,13,17,19,23,29,31,37,41,43,47,53}

def hits (s : Finset ℕ) (N m : ℕ) : Finset ℕ :=
  s.filter (fun p => ¬p ∣ N ∧ p ∣ m)

def sieveWeight (N m : ℕ) : ℝ :=
  if (hits headPrimes N m).Nonempty then 0 else
    1 - ((hits tailPrimes N m).card : ℝ) + ((hits tailPrimes N m).card.choose 2 : ℝ)

theorem sieveWeight_nonneg (N m : ℕ) : 0 ≤ sieveWeight N m := by
  unfold sieveWeight
  split
  · rfl
  · let k := (hits tailPrimes N m).card
    have h := LowerOrdinary.second_order_bonferroni k
    have h0 : (0:ℤ) ≤ if k=0 then 1 else 0 := by split <;> norm_num
    exact_mod_cast h0.trans h

private theorem small_sieve_primes :
    ∀ q ∈ headPrimes ∪ tailPrimes, q.Prime ∧ q ≤ 53 := by decide +kernel

private theorem prime_untouched {p N : ℕ} (hp : p.Prime) (hlarge : 53 < p) :
    sieveWeight N p = 1 := by
  have h (s : Finset ℕ) (hs : s ⊆ headPrimes ∪ tailPrimes) : hits s N p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hmem,_,hd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqprime,hqsize⟩ := small_sieve_primes q (hs hmem)
    have heq := (Nat.prime_dvd_prime_iff_eq hqprime hp).mp hd
    omega
  simp [sieveWeight, h _ Finset.subset_union_left, h _ Finset.subset_union_right]

def enlargedTriples (N : ℕ) : Finset Triple :=
  ((Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))).filter
    fun t => t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ product t < N ∧
      65/16 < Real.log t.1 ∧ Real.log t.1 ≤ 12.625

def enlargedTerm (N : ℕ) (t : Triple) : ℝ :=
  Real.log N * switchedWeight ((product t:ℝ)/N) *
    longWindow (shortLeft t.1) (Real.log t.2.1) *
    longWindow (shortLeft t.1) (Real.log t.2.2) * sieveWeight N (N-product t) / 4

def enlargedSum (N : ℕ) : ℝ := ∑ t ∈ enlargedTriples N, enlargedTerm N t

private theorem log_nat_nonnegative (n : ℕ) : 0 ≤ Real.log (n:ℝ) := by
  cases n with
  | zero => simp
  | succ n => apply Real.log_nonneg; exact_mod_cast Nat.succ_pos n

private theorem enlarged_nonnegative (N : ℕ) (t : Triple) (ht : t ∈ enlargedTriples N) :
    0 ≤ enlargedTerm N t := by
  have hp := (Finset.mem_filter.mp ht).2.2.2.2.1
  have hN : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt hp
  have hx : (product t:ℝ)/N ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast hp.le)
  unfold enlargedTerm
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (log_nat_nonnegative _) (switchedWeight_nonneg (by positivity) hx))
    (le_max_left _ _)) (le_max_left _ _)) (sieveWeight_nonneg _ _)) (by norm_num)

private theorem medium_log_bounds {N q r s : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hsmall : ordinaryCutoff < q)
    (hrLarge : mediumCutoff < r) (hsLarge : mediumCutoff < s) (hm : q*r*s < N)
    (hN : Real.log N ≤ 43) :
    65/16 < Real.log q ∧ Real.log q ≤ 12.625 ∧
    longWindow (shortLeft q) (Real.log r) = 1 ∧ longWindow (shortLeft q) (Real.log s) = 1 := by
  have hqp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hrp : (0:ℝ) < r := by exact_mod_cast hr.pos
  have hsp : (0:ℝ) < s := by exact_mod_cast hs.pos
  have hqlog := (Real.lt_log_iff_exp_lt hqp).mpr hsmall
  have hrlog := (Real.lt_log_iff_exp_lt hrp).mpr hrLarge
  have hslog := (Real.lt_log_iff_exp_lt hsp).mpr hsLarge
  have hprod : Real.log q + Real.log r + Real.log s < 43 := by
    have hlt : (q:ℝ)*r*s < N := by exact_mod_cast hm
    have hlog := Real.log_lt_log (mul_pos (mul_pos hqp hrp) hsp) hlt
    rw [Real.log_mul (mul_pos hqp hrp).ne' hsp.ne', Real.log_mul hqp.ne' hrp.ne'] at hlog
    linarith
  have hleft : shortLeft q < Real.log q := by
    unfold shortLeft
    split
    · exact hqlog
    · rename_i hh; exact lt_of_not_ge hh
  obtain ⟨hu,hb,hc⟩ := long_window_plateau hleft hrlog hslog hprod
  exact ⟨hqlog,hu.le,window_on_plateau hrlog.le hb.le,window_on_plateau hslog.le hc.le⟩

private theorem pair_for_prime {N p q r s : ℕ}
    (hp : p.Prime) (hpN : p < N) (hlarge : 53 < p)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hz : ordinaryCutoff < q)
    (hrLarge : mediumCutoff < r) (hsLarge : mediumCutoff < s)
    (heq : N-p = q*r*s) (hNlog : Real.log N ≤ 43) :
    (q,r,s) ∈ enlargedTriples N ∧ N - product (q,r,s) = p ∧
      primeWeight N p / 4 ≤ enlargedTerm N (q,r,s) := by
  have hNnat : 0 < N := hp.pos.trans hpN
  have hm : q*r*s < N := by omega
  have hqr : q ∣ q*r*s := dvd_trans (dvd_mul_right q r) (dvd_mul_right (q*r) s)
  have hrr : r ∣ q*r*s := dvd_trans (dvd_mul_left r q) (dvd_mul_right (q*r) s)
  have hsr : s ∣ q*r*s := dvd_mul_left s (q*r)
  have hpos := Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) hs.pos
  have qN := (Nat.le_of_dvd hpos hqr).trans_lt hm
  have rN := (Nat.le_of_dvd hpos hrr).trans_lt hm
  have sN := (Nat.le_of_dvd hpos hsr).trans_lt hm
  obtain ⟨hl,hu,hwr,hws⟩ := medium_log_bounds hq hr hs hz hrLarge hsLarge hm hNlog
  have hcomp : N-product (q,r,s) = p := by change N-q*r*s=p; omega
  refine ⟨Finset.mem_filter.mpr ⟨by simp [qN,rN,sN],hq,hr,hs,hm,hl,hu⟩,hcomp,?_⟩
  have hrN : (0:ℝ) < N := by exact_mod_cast hNnat
  have hx0 : (0:ℝ) ≤ (q*r*s:ℕ)/ (N:ℝ) := by positivity
  have hx1 : ((q*r*s:ℕ):ℝ)/N < 1 := (div_lt_one hrN).mpr (by exact_mod_cast hm)
  have hw := switchedWeight_majorizes hrN hNlog hx0 hx1
  have hcast : (q*r*s:ℕ) + p = N := by omega
  have hcast' : ((q*r*s:ℕ):ℝ) + p = N := by exact_mod_cast hcast
  have hone : 1-((q*r*s:ℕ):ℝ)/N = (p:ℝ)/N := by field_simp; linarith
  have htwo : 1-(p:ℝ)/N = ((q*r*s:ℕ):ℝ)/N := by field_simp; linarith
  have hp' : (N:ℝ)*(1-((q*r*s:ℕ):ℝ)/N) = p := by rw [hone]; field_simp
  rw [hp',hone] at hw
  unfold enlargedTerm primeWeight
  rw [hcomp, prime_untouched hp hlarge, hwr, hws, htwo]
  simpa only [product, mul_one] using (div_le_div_of_nonneg_right hw (by norm_num : (0:ℝ) ≤ 4))

private def sharpPrimes (N : ℕ) : Finset ℕ :=
  (survivingPrimes N).filter (fun p => SwitchedTriple (N-p) ordinaryCutoff mediumCutoff)

def endpointHalfCharge (N : ℕ) : ℝ :=
  (∑ p ∈ (sharpPrimes N).filter (fun p => p ≤ 53), primeWeight N p) / 2

/-- Exact finite reduction to the ordered, windowed, upper-sieved sequence. -/
theorem sharp_charge_le_ordered_sieve (N : ℕ) (hNlog : Real.log N ≤ 43) :
    sharpSwitchedHalfCharge N ≤ endpointHalfCharge N + enlargedSum N := by
  let large := (sharpPrimes N).filter (fun p => 53 < p)
  have hf (p : ℕ) (hpl : p ∈ large) :
      primeWeight N p / 2 ≤ ∑ t ∈ (enlargedTriples N).filter
        (fun t => N-product t = p), enlargedTerm N t := by
    obtain ⟨hp, hlarge⟩ := Finset.mem_filter.mp hpl
    obtain ⟨hsurvive, q,r,s,hq,hr,hs,hz,_,hrl,hsl,hrs,heq⟩ := Finset.mem_filter.mp hp
    have hprime := (Finset.mem_filter.mp hsurvive).2.1
    have hpN := Finset.mem_range.mp (Finset.mem_filter.mp hsurvive).1
    obtain ⟨hm₁,hc₁,hw₁⟩ := pair_for_prime hprime hpN hlarge hq hr hs hz hrl hsl heq hNlog
    have heq' : N-p=q*s*r := by rw [heq]; ring
    obtain ⟨hm₂,hc₂,hw₂⟩ := pair_for_prime hprime hpN hlarge hq hs hr hz hsl hrl heq' hNlog
    have hne : ((q,r,s):Triple) ≠ (q,s,r) := fun he => hrs (congrArg (fun t : Triple => t.2.1) he)
    have hsub : ({(q,r,s),(q,s,r)} : Finset Triple) ⊆ (enlargedTriples N).filter
        (fun t => N-product t = p) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hm₁,hc₁⟩
      · exact Finset.mem_filter.mpr ⟨hm₂,hc₂⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f:=enlargedTerm N) hsub
      (fun t ht _ => enlarged_nonnegative N t (Finset.mem_filter.mp ht).1)
    simp [hne] at hsum
    linarith
  have hbound := Finset.sum_le_sum (s:=large) hf
  simp_rw [Finset.sum_filter] at hbound
  rw [Finset.sum_comm] at hbound
  have hle : (∑ t ∈ enlargedTriples N, ∑ p ∈ large,
      if N-product t=p then enlargedTerm N t else 0) ≤ enlargedSum N := by
    apply Finset.sum_le_sum
    intro t ht
    by_cases h : N-product t ∈ large
    · simp [h]
    · simp [h, enlarged_nonnegative N t ht]
  have hla := hbound.trans hle
  unfold sharpSwitchedHalfCharge endpointHalfCharge
  change (∑ p ∈ sharpPrimes N, primeWeight N p)/2 ≤ _
  have hsplit := Finset.sum_filter_add_sum_filter_not (sharpPrimes N)
    (fun p => p ≤ 53) (primeWeight N)
  simp only [not_le] at hsplit
  change _ + (∑ p ∈ large, primeWeight N p) = _ at hsplit
  rw [← Finset.sum_div] at hla
  linarith

private theorem cutoff_lt_sixty_four : ordinaryCutoff < 64 := by
  change Real.exp (65/16:ℝ) < 64
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mp
  have hlog : Real.log (64:ℝ) = 6*Real.log 2 := by
    rw [show (64:ℝ)=2^6 by norm_num, Real.log_pow]
    norm_num
  linarith [Real.log_two_gt_d9]

private def allSmall : Finset ℕ := (Finset.range 64).filter (fun p => 2 < p ∧ p.Prime)

private theorem finite_product : (0.16:ℝ) ≤ ∏ p ∈ allSmall, (1-1/((p:ℝ)-1)) := by
  have hq : (16/100:ℚ) ≤ ∏ p ∈ allSmall, (1-1/((p:ℚ)-1)) := by decide +kernel
  convert (Rat.cast_le.mpr hq : ((16/100:ℚ):ℝ) ≤ _) using 1 <;> norm_num

theorem lowerProduct_coarse (N : ℕ) : 0.16 ≤ lowerProduct N := by
  unfold lowerProduct
  refine finite_product.trans (Finset.prod_le_prod_of_subset_of_le_one₀ ?_ ?_ ?_)
  · intro p hp
    obtain ⟨hm,hpprime,hp2,_⟩ := Finset.mem_filter.mp hp
    have hz : (⌊Real.exp (65/16:ℝ)⌋₊:ℝ) < 64 :=
      (Nat.floor_le (Real.exp_pos _).le).trans_lt cutoff_lt_sixty_four
    have hz' : ⌊Real.exp (65/16:ℝ)⌋₊ < 64 := by exact_mod_cast hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega),
       hp2,hpprime⟩
  · intro p hp
    have hh : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  · intro p hp _
    have hh : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
    exact sub_le_self _ (div_nonneg (by norm_num) (by linarith))

theorem endpoint_budget (N : ℕ) (hlo : 42.83 ≤ Real.log N) (hhi : Real.log N ≤ 43) :
    endpointHalfCharge N ≤ (3.1/10^31) * ((N:ℝ)/6 * lowerProduct N) := by
  have hNp : 0 < N := by
    by_contra! h
    have hzero : N = 0 := by omega
    norm_num [hzero] at hlo
  have hR : (0:ℝ) < N := by exact_mod_cast hNp
  let small := (sharpPrimes N).filter (fun p => p ≤ 53)
  have hpoint (p : ℕ) (hp : p ∈ small) : primeWeight N p ≤ 43*(p:ℝ)/N := by
    obtain ⟨hps,hsmall⟩ := Finset.mem_filter.mp hp
    have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp hps).1).1
    have hpN := Finset.mem_range.mp hm
    have hprime := (Finset.mem_filter.mp (Finset.mem_filter.mp hps).1).2.1
    have hl : Real.log (p:ℝ) ≤ Real.log (N:ℝ) :=
      Real.log_le_log (by exact_mod_cast hprime.pos) (by exact_mod_cast hpN.le)
    have hpn : 0 ≤ (p:ℝ)/N := by positivity
    unfold primeWeight
    calc
      _ ≤ Real.log p * ((p:ℝ)/N) := mul_le_of_le_one_right
        (mul_nonneg (log_nat_nonnegative _) hpn) (by linarith)
      _ ≤ 43*((p:ℝ)/N) := mul_le_mul_of_nonneg_right (hl.trans hhi) hpn
      _ = _ := by ring
  have hsub : small ⊆ Finset.range 54 := by
    intro p hp
    exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega)
  have hsum := (Finset.sum_le_sum (s:=small) hpoint).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 43*(p:ℝ)/N) hsub
      (fun _ _ _ => by positivity))
  rw [← Finset.sum_div, ← Finset.mul_sum] at hsum
  have htri : ∑ p ∈ Finset.range 54, (p:ℝ) = 1431 := by norm_num [Finset.sum_range_succ]
  rw [htri] at hsum
  have eN := Real.exp_le_exp.mpr hlo
  rw [Real.exp_log hR] at eN
  have hn2 : (Real.exp 42.83)^2 ≤ (N:ℝ)^2 := pow_le_pow_left₀ (Real.exp_pos _).le eN 2
  have he : (2846:ℝ) < Real.exp (2*(65/16)) := by
    have hh : (2.71:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow := pow_lt_pow_left₀ hh (by norm_num : (0:ℝ) ≤ 2.71) (by decide : 8 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow
    have hmon := Real.exp_le_exp.mpr (show ((8:ℕ):ℝ)*1 ≤ 2*(65/16) by norm_num)
    norm_num at hpow
    linarith
  have hcert := LowerSwitch.small_prime_endpoint
  rw [show (4.0625:ℝ) = 65/16 by norm_num, Real.exp_sub] at hcert
  have hexp : Real.exp (2*(42.83:ℝ)) = (Real.exp 42.83)^2 := by
    simpa using Real.exp_nat_mul (42.83:ℝ) 2
  norm_num only at he
  change _ < (3.1:ℝ)/10^31 at hcert
  have hnorm : (43:ℝ)*1431/2 ≤ (3.1/10^31)*(N:ℝ)^2/6*0.16 := by
    rw [hexp] at hcert
    field_simp [Real.exp_pos] at hcert
    nlinarith only [he, hcert, hn2]
  change (∑ p ∈ small, primeWeight N p)/2 ≤ _
  have hclean : (43*(1431:ℝ)/N)/2 ≤ (3.1/10^31)*((N:ℝ)/6*0.16) := by
    field_simp
    nlinarith only [hnorm]
  exact ((div_le_div_of_nonneg_right hsum (by norm_num)).trans hclean).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (lowerProduct_coarse N) (by positivity))
      (by norm_num))

/-- The two conductor blocks as they actually occur for this even integer.
The local principal density in each sieve modulus is 1/φ(d). -/
def retained (primes : Finset ℕ) (N : ℕ) : Finset ℕ := primes.filter (fun p => ¬p ∣ N)

private def g (p : ℕ) : ℚ := 1/((p:ℚ)-1)

private def localProduct (s : Finset ℕ) : ℚ := ∏ p ∈ s, (1-g p)

private def secondMass (s : Finset ℕ) : ℚ :=
  1 - (∑ p ∈ s, g p) + ∑ p ∈ s, ∑ q ∈ s.filter (p < ·), g p*g q

def localPrincipal (N : ℕ) : ℝ :=
  ((localProduct (retained headPrimes N) * secondMass (retained tailPrimes N) : ℚ):ℝ)

private theorem cutoff_bounds : 53 < ordinaryCutoff ∧ ordinaryCutoff < 59 := by
  change _ < Real.exp (65/16:ℝ) ∧ Real.exp (65/16:ℝ) < _
  constructor
  · have hh : (2.71:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hp := pow_lt_pow_left₀ hh (by norm_num : (0:ℝ) ≤ 2.71) (by decide : 4 ≠ 0)
    rw [← Real.exp_nat_mul] at hp
    have hm := Real.exp_le_exp.mpr (show ((4:ℕ):ℝ)*1 ≤ 65/16 by norm_num)
    norm_num at hp
    linarith
  · apply (Real.lt_log_iff_exp_lt (by norm_num)).mp
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 64/59)
    rw [Real.log_div (by norm_num) (by norm_num), show (64:ℝ)=2^6 by norm_num, Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]

private theorem exact_sieve_set (N : ℕ) :
    (Finset.range (⌊Real.exp (65/16:ℝ)⌋₊+1)).filter (fun p => p.Prime ∧ 2<p ∧ ¬p ∣ N) =
      retained headPrimes N ∪ retained tailPrimes N := by
  have hp59 : (Finset.range 59).filter (fun p => p.Prime ∧ 2<p) = headPrimes ∪ tailPrimes := by
    decide +kernel
  ext p
  constructor
  · intro hp
    obtain ⟨hm,hp,ht,hn⟩ := Finset.mem_filter.mp hp
    have hf : (⌊Real.exp (65/16:ℝ)⌋₊:ℝ) < 59 := (Nat.floor_le (Real.exp_pos _).le).trans_lt cutoff_bounds.2
    have hf' : ⌊Real.exp (65/16:ℝ)⌋₊ < 59 := by exact_mod_cast hf
    have ha : p ∈ (Finset.range 59).filter (fun p => p.Prime ∧ 2<p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega),hp,ht⟩
    rw [hp59] at ha
    rcases Finset.mem_union.mp ha with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hn⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,hn⟩)
  · intro hp
    have ha : p ∈ headPrimes ∪ tailPrimes ∧ ¬p ∣ N := by
      rcases Finset.mem_union.mp hp with h | h
      · exact ⟨Finset.mem_union_left _ (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
      · exact ⟨Finset.mem_union_right _ (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
    have hle := (small_sieve_primes p ha.1).2
    have hz : (p:ℝ) ≤ Real.exp (65/16) := (by exact_mod_cast hle : (p:ℝ) ≤ 53).trans cutoff_bounds.1.le
    have hb := ha.1
    rw [←hp59] at hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hz)),
      (Finset.mem_filter.mp hb).2.1,(Finset.mem_filter.mp hb).2.2,ha.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem all_tail_subsets : ∀ s ∈ tailPrimes.powerset,
    secondMass s ≤ (1028068/1000000:ℚ)*localProduct s := by decide +kernel

theorem principal_factor_bound (N : ℕ) : localPrincipal N ≤ 1.028068 * lowerProduct N := by
  have hh : (0:ℚ) ≤ localProduct (retained headPrimes N) := by
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨hm,_⟩ := Finset.mem_filter.mp hp
    have hhead : ∀ q ∈ headPrimes, 2 < q := by decide +kernel
    have h₂ : (2:ℚ) < p := by exact_mod_cast hhead p hm
    unfold g
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have ht := all_tail_subsets (retained tailPrimes N) (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  have hq := mul_le_mul_of_nonneg_left ht hh
  have hdisj : Disjoint (retained headPrimes N) (retained tailPrimes N) := by
    have h : Disjoint headPrimes tailPrimes := by decide +kernel
    exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  unfold lowerProduct localPrincipal
  rw [exact_sieve_set, Finset.prod_union hdisj]
  calc _ ≤ ((localProduct (retained headPrimes N) *
      ((1028068/1000000:ℚ) * localProduct (retained tailPrimes N)) : ℚ):ℝ) := Rat.cast_le.mpr hq
    _ = _ := by push_cast; simp [localProduct,g]; ring

theorem retained_product (N : ℕ) : lowerProduct N =
    ∏ p ∈ retained headPrimes N ∪ retained tailPrimes N, (1-1/((p:ℝ)-1)) := by
  unfold lowerProduct
  rw [exact_sieve_set]

end
end ChenSections.LowerSwitchedProof
