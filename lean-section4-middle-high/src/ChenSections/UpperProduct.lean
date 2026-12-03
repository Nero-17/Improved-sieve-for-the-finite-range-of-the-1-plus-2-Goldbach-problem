import ChenSections.UpperErrors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp

/-! Exact Euler-factor decomposition in the ordinary branch of Section 3. -/
namespace ChenSections.UpperProduct

open scoped BigOperators
noncomputable section

def primesBelow (x : ℝ) : Finset ℕ :=
  (Finset.range ⌈x⌉₊).filter Nat.Prime

theorem mem_primesBelow {p : ℕ} {x : ℝ} :
    p ∈ primesBelow x ↔ p.Prime ∧ (p:ℝ) < x := by
  simp only [primesBelow, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  tauto

def oddPrimesBelow (x : ℝ) : Finset ℕ := (primesBelow x).filter (fun p => 2 < p)

def sieveFactor (p : ℕ) : ℝ := 1 - 1/((p:ℝ)-1)

def mertensFactor (p : ℕ) : ℝ := 1 - 1/(p:ℝ)

def twinFactor (p : ℕ) : ℝ := 1 - 1/((p:ℝ)-1)^2

def sieveProduct (N : ℕ) (x : ℝ) : ℝ :=
  ∏ p ∈ (primesBelow x).filter (fun p => ¬ p ∣ N), sieveFactor p

def finiteTwinProduct (x : ℝ) : ℝ := ∏ p ∈ oddPrimesBelow x, twinFactor p

def infiniteTwinProduct : ℝ := ∏' p : Manuscript.OddPrime, twinFactor p.val

def largeDivisorProduct (N : ℕ) (x : ℝ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (fun p : ℕ => 2 < p ∧ x ≤ (p:ℝ)), sieveFactor p

theorem sieveFactor_eq {p : ℕ} (hp : 2 < p) :
    sieveFactor p = mertensFactor p * twinFactor p := by
  have hr : (2:ℝ) < p := by exact_mod_cast hp
  unfold sieveFactor mertensFactor twinFactor
  field_simp [ne_of_gt (by linarith : 0 < (p:ℝ)-1), ne_of_gt (by linarith : 0 < (p:ℝ))]
  ring

private lemma sieveFactor_pos {p : ℕ} (hp : 2 < p) : 0 < sieveFactor p := by
  have hr : (2:ℝ) < p := by exact_mod_cast hp
  unfold sieveFactor
  apply sub_pos.mpr
  exact (div_lt_one (by linarith)).2 (by linarith)

private lemma transfer_factors (S D : Finset ℕ) :
    (∏ p ∈ S \ D, sieveFactor p) * (∏ p ∈ D, sieveFactor p) =
      (∏ p ∈ S, sieveFactor p) * (∏ p ∈ D \ S, sieveFactor p) := by
  have h1 : Disjoint (S \ D) D := Finset.disjoint_left.mpr (fun _ h => (Finset.mem_sdiff.mp h).2)
  have h2 : Disjoint S (D \ S) := Finset.disjoint_left.mpr (fun _ hs hd => (Finset.mem_sdiff.mp hd).2 hs)
  rw [← Finset.prod_union h1, ← Finset.prod_union h2]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

/-- This identity uses the actual strict Mertens and twin products. A prime divisor
equal to the cutoff occurs in the large-divisor correction. -/
theorem ordinary_product_factorization (N : ℕ) (x : ℝ)
    (hN : N ≠ 0) (heven : Even N) (hx : 2 < x) :
    sieveProduct N x * Real.log x / Manuscript.singularSeries N =
      (Real.exp Real.eulerMascheroniConstant * Real.log x *
          ∏ p ∈ primesBelow x, mertensFactor p) *
        (finiteTwinProduct x / infiniteTwinProduct) * largeDivisorProduct N x := by
  let S := oddPrimesBelow x
  let D := N.primeFactors.filter (fun p => 2 < p)
  have hmemD (p : ℕ) : p ∈ D ↔ p.Prime ∧ p ∣ N ∧ 2 < p := by
    simp only [D, Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero hN]
    tauto
  have hmemS (p : ℕ) : p ∈ S ↔ p.Prime ∧ (p:ℝ) < x ∧ 2 < p := by
    simp only [S, oddPrimesBelow, Finset.mem_filter, mem_primesBelow]
    tauto
  have htwo : 2 ∣ N := even_iff_two_dvd.mp heven
  have hsurv : (primesBelow x).filter (fun p => ¬ p ∣ N) = S \ D := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, mem_primesBelow, hmemD, hmemS]
    by_cases h : p = 2
    · subst p; simp [htwo]
    · by_cases hp : p.Prime
      · have := hp.two_le
        have hodd : 2 < p := by omega
        simp [hp, hodd]
      · simp [hp]
  have hlarge : D \ S = N.primeFactors.filter (fun p : ℕ => 2 < p ∧ x ≤ (p:ℝ)) := by
    ext p
    simp only [Finset.mem_sdiff, hmemD, hmemS, Finset.mem_filter,
      Nat.mem_primeFactors_of_ne_zero hN]
    by_cases h : (p:ℝ) < x
    · simp [h, not_le.mpr h]; tauto
    · simp [h, le_of_not_gt h]; tauto
  have hmertens : (∏ p ∈ primesBelow x, mertensFactor p) =
      (1/2) * ∏ p ∈ S, mertensFactor p := by
    have heq : primesBelow x = insert 2 S := by
      ext p
      simp only [mem_primesBelow, Finset.mem_insert, hmemS]
      by_cases h : p = 2
      · subst p
        simp [Nat.prime_two, hx]
      · constructor
        · rintro ⟨hp,hpx⟩
          exact Or.inr ⟨hp,hpx,by have := hp.two_le; omega⟩
        · rintro (heq | ⟨hp,hpx,_⟩)
          · contradiction
          · exact ⟨hp,hpx⟩
    have ht : 2 ∉ S := by simp [hmemS]
    rw [heq, Finset.prod_insert ht]
    norm_num [mertensFactor]
  have heuler : (∏ p ∈ S, sieveFactor p) =
      (∏ p ∈ S, mertensFactor p) * finiteTwinProduct x := by
    change _ = (∏ p ∈ S, mertensFactor p) * ∏ p ∈ S, twinFactor p
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => sieveFactor_eq ((hmemS p).mp hp).2.2)
  have hinv : (∏ p ∈ D, ((p:ℝ)-1)/((p:ℝ)-2)) = (∏ p ∈ D, sieveFactor p)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hr : (2:ℝ) < p := by exact_mod_cast ((hmemD p).mp hp).2.2
    unfold sieveFactor
    have h : 1-1/((p:ℝ)-1) = ((p:ℝ)-2)/((p:ℝ)-1) := by
      field_simp [ne_of_gt (by linarith : 0 < (p:ℝ)-1)]
      ring
    rw [h, inv_div]
  have hseries : Manuscript.singularSeries N =
      2 * (Real.exp Real.eulerMascheroniConstant)⁻¹ * infiniteTwinProduct *
      (∏ p ∈ D, sieveFactor p)⁻¹ := by
    unfold Manuscript.singularSeries
    rw [Real.exp_neg, ← hinv]
    rfl
  have hv : 0 < ∏ p ∈ D, sieveFactor p :=
    Finset.prod_pos (fun p hp => sieveFactor_pos ((hmemD p).mp hp).2.2)
  have hc : 0 < infiniteTwinProduct := Manuscript.oddPrime_product_pos
  have hl : (∏ p ∈ D \ S, sieveFactor p) = largeDivisorProduct N x := by rw [hlarge]; rfl
  unfold sieveProduct
  rw [hsurv, hseries, hmertens]
  calc
    _ = ((∏ p ∈ S \ D, sieveFactor p)*(∏ p ∈ D, sieveFactor p)) *
        (Real.exp Real.eulerMascheroniConstant * Real.log x / (2*infiniteTwinProduct)) := by
      field_simp [ne_of_gt hv, ne_of_gt hc, Real.exp_ne_zero]
    _ = _ := by rw [transfer_factors, heuler, hl]; ring

/-- The discarded large divisors change the product by at most ω(N)/(x-1). -/
theorem largeDivisorProduct_deviation (N : ℕ) (x : ℝ) (hx : 2 < x) :
    |largeDivisorProduct N x - 1| ≤ N.primeFactors.card / (x-1) := by
  let D := N.primeFactors.filter (fun p : ℕ => 2 < p ∧ x ≤ (p:ℝ))
  have hp (p : ℕ) (hp : p ∈ D) : 2 < p ∧ x ≤ (p:ℝ) := (Finset.mem_filter.mp hp).2
  have hD : D ⊆ N.primeFactors := Finset.filter_subset _ _
  have hsum : ∑ p ∈ D, 1/((p:ℝ)-1) ≤ N.primeFactors.card / (x-1) := by
    calc
      _ ≤ ∑ _p ∈ D, 1/(x-1) := Finset.sum_le_sum (fun p h =>
        one_div_le_one_div_of_le (by linarith) (by linarith [(hp p h).2]))
      _ = D.card / (x-1) := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hD) (by linarith)
  have hl := UpperErrors.product_loss_bound D (fun p => 1/((p:ℝ)-1)) (fun p h =>
    one_div_nonneg.mpr (by linarith [(hp p h).2])) (fun p h =>
      (div_le_one (by linarith [(hp p h).2])).2 (by linarith [(hp p h).2]))
  have hu : (∏ p ∈ D, sieveFactor p) ≤ 1 := by
    apply Finset.prod_le_one₀
    · exact fun p h => (sieveFactor_pos (hp p h).1).le
    · exact fun p h => sub_le_self _ (one_div_nonneg.mpr (by linarith [(hp p h).2]))
  change |(∏ p ∈ D, sieveFactor p) - 1| ≤ _
  rw [abs_of_nonpos (by linarith)]
  change 1 - ∑ p ∈ D, 1/((p:ℝ)-1) ≤ ∏ p ∈ D, sieveFactor p at hl
  linarith

private lemma twinFactor_pos {p : ℕ} (hp : 2 < p) : 0 < twinFactor p := by
  have hr : (2:ℝ) < p := by exact_mod_cast hp
  unfold twinFactor
  apply sub_pos.mpr
  apply (div_lt_one (sq_pos_of_pos (by linarith))).mpr
  nlinarith [sq_nonneg ((p:ℝ)-2)]

private lemma twinFactor_le_one (p : ℕ) : twinFactor p ≤ 1 :=
  sub_le_self _ (by positivity)

/-- Telescoping after adjoining all the composite numbers in the omitted range. -/
theorem integer_twin_product (m k : ℕ) (hm : 2 < m) :
    ∏ p ∈ Finset.Ico m (m+k), twinFactor p =
      (((m:ℝ)-2)/((m:ℝ)-1)) * (((m:ℝ)+k-1)/((m:ℝ)+k-2)) := by
  have hr : (2:ℝ) < m := by exact_mod_cast hm
  induction k with
  | zero =>
    simp only [Finset.Ico_self, Finset.prod_empty, Nat.cast_zero, add_zero]
    field_simp [ne_of_gt (by linarith : 0 < (m:ℝ)-1), ne_of_gt (by linarith : 0 < (m:ℝ)-2)]
  | succ k ih =>
    rw [Nat.add_succ, Finset.prod_Ico_succ_top (by omega), ih]
    unfold twinFactor
    push_cast
    have hk : (0:ℝ) ≤ k := by positivity
    field_simp [ne_of_gt (by linarith : 0 < (m:ℝ)-1),
      ne_of_gt (by linarith : 0 < (m:ℝ)+k-1), ne_of_gt (by linarith : 0 < (m:ℝ)+k-2),
      ne_of_gt (by linarith : 0 < (m:ℝ)+(k+1)-2)]
    ring

private lemma tail_lower (t : Finset ℕ) (x : ℝ) (hx : 2 < x)
    (ht : ∀ p ∈ t, x ≤ (p:ℝ)) :
    (x-2)/(x-1) ≤ ∏ p ∈ t, twinFactor p := by
  let m := ⌈x⌉₊
  let k := t.sup id + 1
  have hxm : x ≤ (m:ℝ) := Nat.le_ceil x
  have hmR : (2:ℝ) < m := hx.trans_le hxm
  have hm : 2 < m := by exact_mod_cast hmR
  have hsub : t ⊆ Finset.Ico m (m+k) := by
    intro p hp
    refine Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr (ht p hp), ?_⟩
    have : p ≤ t.sup id := Finset.le_sup (f := id) hp
    dsimp [k]; omega
  calc
    (x-2)/(x-1) ≤ ((m:ℝ)-2)/((m:ℝ)-1) :=
      (div_le_div_iff₀ (by linarith) (by linarith)).2 (by nlinarith)
    _ ≤ ((m:ℝ)-2)/((m:ℝ)-1) * (((m:ℝ)+k-1)/((m:ℝ)+k-2)) := by
      have hk : (0:ℝ) ≤ k := by positivity
      apply le_mul_of_one_le_right (div_nonneg (by linarith) (by linarith))
      exact (one_le_div (by linarith)).2 (by linarith)
    _ = _ := (integer_twin_product m k hm).symm
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_le_one₀ hsub
      (fun p hp => (twinFactor_pos (lt_of_lt_of_le hm (Finset.mem_Ico.mp hp).1)).le)
      (fun p _ _ => twinFactor_le_one p)

/-- A stronger error than the exponential majorant in Section 3. -/
theorem twinProduct_ratio (x : ℝ) (hx : 2 < x) :
    1 ≤ finiteTwinProduct x / infiniteTwinProduct ∧
      finiteTwinProduct x / infiniteTwinProduct ≤ 1 + 1/(x-2) := by
  classical
  have hc : 0 < infiniteTwinProduct := Manuscript.oddPrime_product_pos
  have hfront : 0 ≤ finiteTwinProduct x := Finset.prod_nonneg
    (fun p hp => (twinFactor_pos (Finset.mem_filter.mp hp).2).le)
  have hsmall (p : ℕ) (hp : p ∈ oddPrimesBelow x) : p.Prime ∧ 2 < p :=
    ⟨(mem_primesBelow.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩
  have hb : ∀ᶠ s : Finset Manuscript.OddPrime in Filter.atTop,
      finiteTwinProduct x * ((x-2)/(x-1)) ≤ ∏ p ∈ s, twinFactor p.val ∧
        (∏ p ∈ s, twinFactor p.val) ≤ finiteTwinProduct x := by
    apply Filter.eventually_atTop.2
    refine ⟨(oddPrimesBelow x).subtype (fun p => p.Prime ∧ 2 < p), ?_⟩
    intro s hs
    let naturals := s.image Subtype.val
    have hinc : oddPrimesBelow x ⊆ naturals := by
      intro p hp
      exact Finset.mem_image.mpr ⟨⟨p,hsmall p hp⟩, hs (Finset.mem_subtype.mpr hp),rfl⟩
    let tail := naturals \ oddPrimesBelow x
    have hpodd (p : ℕ) (hp : p ∈ naturals) : p.Prime ∧ 2 < p := by
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
      exact q.property
    have htail (p : ℕ) (hp : p ∈ tail) : x ≤ (p:ℝ) := by
      obtain ⟨hn,hs'⟩ := Finset.mem_sdiff.mp hp
      by_contra! hlt
      exact hs' (Finset.mem_filter.mpr ⟨mem_primesBelow.mpr ⟨(hpodd p hn).1,hlt⟩,
        (hpodd p hn).2⟩)
    have split : (∏ p ∈ s, twinFactor p.val) =
        finiteTwinProduct x * ∏ p ∈ tail, twinFactor p := by
      have heq : (∏ p ∈ naturals, twinFactor p) = ∏ p ∈ s, twinFactor p.val :=
        Finset.prod_image (fun p _ q _ h => Subtype.ext h)
      rw [← heq, mul_comm]
      exact (Finset.prod_sdiff (f := twinFactor) hinc).symm
    rw [split]
    constructor
    · exact mul_le_mul_of_nonneg_left (tail_lower tail x hx htail) hfront
    · apply mul_le_of_le_one_right hfront
      apply Finset.prod_le_one₀
      · exact fun p hp => (twinFactor_pos (hpodd p (Finset.mem_sdiff.mp hp).1).2).le
      · exact fun p _ => twinFactor_le_one p
  have hprod : Filter.Tendsto (fun s : Finset Manuscript.OddPrime => ∏ p ∈ s, twinFactor p.val)
      Filter.atTop (nhds infiniteTwinProduct) := Manuscript.oddPrime_product_converges.hasProd
  have hlow := ge_of_tendsto hprod (hb.mono (fun _ h => h.1))
  have hhigh := le_of_tendsto hprod (hb.mono (fun _ h => h.2))
  refine ⟨(one_le_div hc).mpr hhigh, (div_le_iff₀ hc).mpr ?_⟩
  rw [← mul_div_assoc] at hlow
  calc
    finiteTwinProduct x ≤ (infiniteTwinProduct*(x-1))/(x-2) :=
      (le_div_iff₀ (by linarith)).2 ((div_le_iff₀ (by linarith)).1 hlow)
    _ = _ := by field_simp [ne_of_gt (by linarith : 0 < x-2)]; ring

theorem primeFactors_card_le (N : ℕ) (hN : N ≠ 0) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log N := by
  have hpower : 2^N.primeFactors.card ≤ N := by
    calc
      2^N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, p := Finset.prod_le_prod (fun p hp =>
        (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N)
  have hpowR : (2:ℝ)^N.primeFactors.card ≤ N := by exact_mod_cast hpower
  have hlog := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  have h := mul_le_mul_of_nonneg_left (show (0.5:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (Nat.cast_nonneg (α := ℝ) N.primeFactors.card)
  linarith

/-- Polynomial lower bound for the exponential far out on the half-line. -/
theorem sqrt_above_log (x : ℝ) (hx : 0 < x) (ht : 400 ≤ Real.log x) :
    10^11*Real.log x ≤ Real.sqrt x := by
  have htpos : 0 < Real.log x := by linarith
  have h : (400/24:ℝ)^11 ≤ (Real.log x/24)^11 := by gcongr
  have ha : Real.log x/24 ≤ Real.exp (Real.log x/24) := by
    linarith [Real.add_one_le_exp (Real.log x/24)]
  calc
    _ ≤ (400/24)^11 * (Real.log x/24) := by norm_num; linarith
    _ ≤ (Real.log x/24)^11 * (Real.log x/24) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = (Real.log x/24)^12 := by ring
    _ ≤ (Real.exp (Real.log x/24))^12 := by gcongr
    _ = Real.exp (Real.log x / 2) := by rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
    _ = _ := by rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]; congr 1; ring

/-- The precision in the ordinary Mertens product required for equation (tail-v). -/
theorem ordinary_product_bounds_of_absolute (N : ℕ) (x : ℝ) (hN : N ≠ 0) (heven : Even N)
    (hL : 4600 ≤ Real.log N) (hx : 0 < x) (hxL : 0.089 * Real.log N ≤ Real.log x)
    (hMertens : |Real.exp Real.eulerMascheroniConstant * Real.log x *
        (∏ p ∈ primesBelow x, mertensFactor p) - 1| ≤ 1/10^11) :
    (1-1/10^10) * Manuscript.singularSeries N / Real.log x ≤ sieveProduct N x ∧
      sieveProduct N x ≤ (1+1/10^10) * Manuscript.singularSeries N / Real.log x := by
  have ht : 400 ≤ Real.log x := by linarith
  have htpos : 0 < Real.log x := by linarith
  have hs := sqrt_above_log x hx ht
  have hsq := Real.sq_sqrt hx.le
  have hbig : 10^14 * Real.log x ≤ x := by
    have h := mul_le_mul hs (show 1000 ≤ Real.sqrt x by linarith) (by norm_num)
      (Real.sqrt_nonneg x)
    nlinarith
  have hxr : 2 < x := by linarith
  let M := Real.exp Real.eulerMascheroniConstant * Real.log x * ∏ p ∈ primesBelow x, mertensFactor p
  have hmo : |M-1| ≤ 1/10^11 := hMertens
  have hcr := twinProduct_ratio x hxr
  have hcu : finiteTwinProduct x / infiniteTwinProduct ≤ 1+1/10^11 := by
    refine hcr.2.trans (add_le_add le_rfl ?_)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hdo : |largeDivisorProduct N x-1| ≤ 1/10^11 := by
    refine (largeDivisorProduct_deviation N x hxr).trans ((div_le_iff₀ (by linarith)).2 ?_)
    have hc := primeFactors_card_le N hN
    linarith
  obtain ⟨hml,hmu⟩ := abs_le.mp hmo
  obtain ⟨hdl,hdu⟩ := abs_le.mp hdo
  have hMpos : 0 ≤ M := by linarith
  have hCpos : 0 ≤ finiteTwinProduct x / infiniteTwinProduct := by linarith [hcr.1]
  have hDpos : 0 ≤ largeDivisorProduct N x := by linarith
  have hl : (1-1/10^11) * 1 * (1-1/10^11) ≤
      M * (finiteTwinProduct x / infiniteTwinProduct) * largeDivisorProduct N x :=
    mul_le_mul (mul_le_mul (by linarith) hcr.1 (by norm_num) hMpos)
      (by linarith) (by norm_num) (mul_nonneg hMpos hCpos)
  have hu : M * (finiteTwinProduct x / infiniteTwinProduct) * largeDivisorProduct N x ≤
      (1+1/10^11)*(1+1/10^11)*(1+1/10^11) :=
    mul_le_mul (mul_le_mul (by linarith) hcu hCpos (by norm_num))
      (by linarith) hDpos (by norm_num)
  have heq := ordinary_product_factorization N x hN heven hxr
  change _ = M * (finiteTwinProduct x / infiniteTwinProduct) * largeDivisorProduct N x at heq
  rw [← heq] at hl hu
  have hU := Manuscript.singularSeries_pos N
  constructor
  · exact (div_le_iff₀ htpos).2 ((le_div_iff₀ hU).1 (le_trans (by norm_num) hl))
  · exact (le_div_iff₀ htpos).2 ((div_le_iff₀ hU).1 (le_trans hu (by norm_num)))

/-- Equation (tail-v) from the strict-cutoff Lee--Nosal estimate. -/
theorem ordinary_product_bounds_of_mertens (N : ℕ) (x : ℝ) (hN : N ≠ 0) (heven : Even N)
    (hL : 4600 ≤ Real.log N) (hx : 0 < x) (hxL : 0.089 * Real.log N ≤ Real.log x)
    (hMertens : |Real.exp Real.eulerMascheroniConstant * Real.log x *
        (∏ p ∈ primesBelow x, mertensFactor p) - 1| ≤
        3 * Real.log x / (8 * Real.pi * Real.sqrt x)) :
    (1-1/10^10) * Manuscript.singularSeries N / Real.log x ≤ sieveProduct N x ∧
      sieveProduct N x ≤ (1+1/10^10) * Manuscript.singularSeries N / Real.log x := by
  apply ordinary_product_bounds_of_absolute N x hN heven hL hx hxL
  have hs := sqrt_above_log x hx (by linarith)
  refine hMertens.trans ((div_le_iff₀ (by positivity)).2 ?_)
  have h := mul_le_mul_of_nonneg_right (show 3 ≤ Real.pi from Real.pi_gt_three.le)
    (Real.sqrt_nonneg x)
  norm_num at *
  linarith

def primesAtMost (y : ℝ) : Finset ℕ :=
  (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime

/-- Corollary 1.3(6) of Lee--Nosal, with the authors' closed endpoint. -/
def LeeNosalMertensEstimate : Prop :=
  ∀ y : ℝ, 23.8 ≤ y →
    |Real.exp Real.eulerMascheroniConstant * Real.log y *
        (∏ p ∈ primesAtMost y, mertensFactor p) - 1| ≤
      3 * Real.log y / (8 * Real.pi * Real.sqrt y)

/-- At any cutoff above 23.8, the left limit of the closed-endpoint bound
supplies the strict-cutoff form even when the cutoff itself is prime. -/
theorem strict_mertens_of_closed (hM : LeeNosalMertensEstimate) {x : ℝ} (hx : 23.8 < x) :
    |Real.exp Real.eulerMascheroniConstant * Real.log x *
        (∏ p ∈ primesBelow x, mertensFactor p) - 1| ≤
      3 * Real.log x / (8 * Real.pi * Real.sqrt x) := by
  have hxpos : 0 < x := by linarith
  let last := ⌈x⌉₊-1
  have hlast : (last:ℝ) < x := by
    apply Nat.lt_ceil.mp
    have h : 0 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by simpa using hxpos)
    dsimp [last]
    omega
  let P := ∏ p ∈ primesBelow x, mertensFactor p
  have hA : ContinuousAt (fun y : ℝ =>
      |Real.exp Real.eulerMascheroniConstant * Real.log y * P - 1|) x :=
    (((continuousAt_const.mul (Real.continuousAt_log hxpos.ne')).mul continuousAt_const).sub
      continuousAt_const).abs
  have hB : ContinuousAt (fun y : ℝ => 3 * Real.log y / (8 * Real.pi * Real.sqrt y)) x :=
    (continuousAt_const.mul (Real.continuousAt_log hxpos.ne')).div
      (continuousAt_const.mul Real.continuous_sqrt.continuousAt) (by positivity)
  apply le_of_tendsto_of_tendsto (hA.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio x)))
    (hB.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds hx).filter_mono nhdsWithin_le_nhds,
    (eventually_gt_nhds hlast).filter_mono nhdsWithin_le_nhds] with y hy hmin hlast'
  have hyx : y < x := hy
  have hypos : 0 ≤ y := by linarith
  have hsets : primesAtMost y = primesBelow x := by
    ext p
    simp only [primesAtMost, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      Nat.le_floor_iff hypos, mem_primesBelow]
    constructor
    · rintro ⟨h,hp⟩
      exact ⟨hp,h.trans_lt hyx⟩
    · rintro ⟨hp,hpx⟩
      have hpc : p < ⌈x⌉₊ := Nat.lt_ceil.mpr hpx
      have hpl : p ≤ last := by dsimp [last]; omega
      exact ⟨(by exact_mod_cast hpl : (p:ℝ) ≤ last).trans hlast'.le,hp⟩
  have h := hM y hmin.le
  rwa [hsets] at h

theorem ordinary_product_bounds (hM : LeeNosalMertensEstimate) (N : ℕ) (x : ℝ)
    (hN : N ≠ 0) (heven : Even N) (hL : 4600 ≤ Real.log N) (hx : 0 < x)
    (hxL : 0.089 * Real.log N ≤ Real.log x) :
    (1-1/10^10) * Manuscript.singularSeries N / Real.log x ≤ sieveProduct N x ∧
      sieveProduct N x ≤ (1+1/10^10) * Manuscript.singularSeries N / Real.log x := by
  apply ordinary_product_bounds_of_mertens N x hN heven hL hx hxL
  apply strict_mertens_of_closed hM
  have := Real.log_le_sub_one_of_pos hx
  linarith

end
end ChenSections.UpperProduct
