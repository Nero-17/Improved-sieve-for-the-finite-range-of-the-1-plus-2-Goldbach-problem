import ChenSections.LowerRowProofColumns
import ChenSections.LowerRowProofSieve
namespace ChenSections.LowerRowProof
open Finset Real
noncomputable section

private def blockMembers (P : Finset ℕ) (b : PrimeBlock) :=
  P.filter fun p => b.lo ≤ p ∧ p < b.hi

private theorem blockMembers_card (ds : List ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (b : PrimeBlock) (hb : blockCheck ds b = true) :
    (blockMembers P b).card ≤ b.count := by
  let s := blockMembers P b
  have hinj : Set.InjOn (fun p => p-b.lo) (s:Set ℕ) := by
    intro p hp q hq he
    obtain ⟨-,hp,-⟩ := Finset.mem_filter.mp hp
    obtain ⟨-,hq,-⟩ := Finset.mem_filter.mp hq
    dsimp at he
    omega
  have hsub : s.image (fun p => p-b.lo) ⊆
      (range (b.hi-b.lo)).filter (fun i => (b.lo+i).Prime) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨hpP,hlo,hhi⟩ := Finset.mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    simpa [Nat.add_sub_of_le hlo] using hP p hpP
  calc
    _ = (s.image (fun p => p-b.lo)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := Sieve.primes_card_le_of_gapWord ds _ _ _ _ (of_decide_eq_true hb)

def rowTerm (r : Row) (p : ℕ) : ℝ :=
  if (r.u:ℝ)<log (p:ℝ) ∧ log (p:ℝ)≤r.w then weight r.j r.coeff (log p)/p else 0
private def prefixCost (P : Finset ℕ) (r : Row) (b : ℕ) :=
  ∑ p ∈ P, if p < b then rowTerm r p else 0

structure FeeBounds where
  A : ℚ
  C : ℚ
  D : ℚ
def feeCeiling (j : ℕ) (a : FeeBounds) (w : ℚ) (b : PrimeBlock) : ℚ :=
  a.A / (((b.lo:ℚ)-1) * (if j=1 then 1 else (b.lo:ℚ))) + a.C + a.D*w
def feeUnits (r : Row) (a : FeeBounds) (b : PrimeBlock) : ℕ :=
  ⌈(10^12 : ℚ)*b.count*feeCeiling r.j a r.w b⌉₊

structure FeesValid (r : Row) (a : FeeBounds) : Prop where
  j : r.j=1 ∨ r.j=2
  A : 0 ≤ r.coeff.A ∧ r.coeff.A ≤ (a.A:ℝ)
  C : 0 ≤ r.coeff.C ∧ r.coeff.C ≤ (a.C:ℝ)
  D : 0 ≤ r.coeff.D ∧ r.coeff.D ≤ (a.D:ℝ)
  w : 0 ≤ (r.w:ℝ)

private theorem feeCeiling_nonneg {r a} (ha : FeesValid r a) (b : PrimeBlock) (hlo : 2 ≤ b.lo) :
    (0:ℝ) ≤ (feeCeiling r.j a r.w b : ℝ) := by
  have hA := ha.A.1.trans ha.A.2
  have hC := ha.C.1.trans ha.C.2
  have hD := ha.D.1.trans ha.D.2
  have hw := ha.w
  have hl : 0 ≤ (b.lo:ℝ)-1 := by
    have hh : (2:ℝ) ≤ b.lo := by exact_mod_cast hlo
    linarith
  unfold feeCeiling
  push_cast
  split <;> positivity

private theorem rowTerm_le {r a} (ha : FeesValid r a) {b : PrimeBlock}
    (hlo : 2 ≤ b.lo) {p : ℕ} (hp : p.Prime) (h : b.lo ≤ p) :
    rowTerm r p ≤ (feeCeiling r.j a r.w b:ℝ) := by
  unfold rowTerm
  split_ifs with ht
  · rw [weight_per_prime p hp r.j ha.j r.coeff]
    unfold feeCeiling
    have hb : (1:ℝ) < b.lo := by exact_mod_cast (by omega : 1 < b.lo)
    have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have h' : (b.lo:ℝ) ≤ p := by exact_mod_cast h
    have h₁ : (b.lo:ℝ)-1 ≤ p-1 := by linarith
    have hlog := Real.log_nonneg hp'.le
    have hD := mul_le_mul ha.D.2 ht.2 hlog (ha.D.1.trans ha.D.2)
    rcases ha.j with hj | hj
    · simp only [hj,pow_one,Nat.totient_prime hp,if_true,Nat.cast_sub hp.one_le,
        Nat.cast_sub (by omega : 1 ≤ b.lo),Nat.cast_one,Rat.cast_add,Rat.cast_mul,
        Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,Rat.cast_one,mul_one]
      have hd := div_le_div₀ (ha.A.1.trans ha.A.2) ha.A.2 (sub_pos.mpr hb) h₁
      linarith only [hd,ha.C.2,hD]
    · simp only [hj,show ¬(2:ℕ)=1 by decide,if_false,Nat.totient_prime_pow_succ hp 1,
        pow_one,Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_sub (by omega : 1 ≤ b.lo),
        Nat.cast_one,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_one,Rat.cast_natCast]
      have hbase : ((b.lo:ℝ)-1)*b.lo ≤ p*((p:ℝ)-1) := by
        rw [mul_comm (↑p:ℝ)]
        exact mul_le_mul h₁ h' (by positivity) (by linarith)
      have hd := div_le_div₀ (ha.A.1.trans ha.A.2) ha.A.2 (mul_pos (by linarith : 0<(b.lo:ℝ)-1) (by positivity)) hbase
      linarith only [hd,ha.C.2,hD]
  · exact feeCeiling_nonneg ha b hlo

private theorem appendBlock (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (ds : List ℕ)
    {r a} (ha : FeesValid r a) (b : PrimeBlock) (hlo : 2 ≤ b.lo) (hhi : b.lo ≤ b.hi)
    (hcheck : blockCheck ds b = true) :
    prefixCost P r b.hi ≤ prefixCost P r b.lo + (feeUnits r a b:ℝ)/10^12 := by
  have hcut : prefixCost P r b.hi = prefixCost P r b.lo +
      ∑ p ∈ blockMembers P b, rowTerm r p := by
    unfold prefixCost blockMembers
    rw [sum_filter,←Finset.sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    by_cases hl : p < b.lo
    · simp [hl,hl.trans_le hhi,not_le_of_gt hl]
    · simp [hl,le_of_not_gt hl]
  rw [hcut]
  apply add_le_add le_rfl
  have hb := blockMembers_card ds hP b hcheck
  have hbound : (∑ p ∈ blockMembers P b, rowTerm r p) ≤
      ∑ _p ∈ blockMembers P b, (feeCeiling r.j a r.w b:ℝ) :=
    sum_le_sum fun p hp => rowTerm_le ha hlo (hP p (mem_filter.mp hp).1) (mem_filter.mp hp).2.1
  simp only [sum_const,nsmul_eq_mul] at hbound
  have hcnt := mul_le_mul_of_nonneg_right (show ((blockMembers P b).card:ℝ) ≤ b.count by exact_mod_cast hb)
    (feeCeiling_nonneg ha b hlo)
  have hceil := Nat.le_ceil ((10^12:ℚ)*b.count*feeCeiling r.j a r.w b)
  have hceil' : (((10^12:ℚ)*b.count*feeCeiling r.j a r.w b:ℚ):ℝ) ≤ (feeUnits r a b:ℝ) := by
    unfold feeUnits
    exact_mod_cast hceil
  push_cast at hceil'
  linarith only [hbound,hcnt,hceil']

def adjacent (start stop : ℕ) : List PrimeBlock → Bool
  | [] => decide (start=stop)
  | b::bs => decide (start=b.lo ∧ 2≤b.lo ∧ b.lo≤b.hi) && adjacent b.hi stop bs

private theorem chain_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (ds : List ℕ)
    {r a} (ha : FeesValid r a) (start stop : ℕ) (bs : List PrimeBlock)
    (he : adjacent start stop bs = true) (hc : bs.all (blockCheck ds) = true) :
    prefixCost P r stop ≤ prefixCost P r start + (((bs.map (feeUnits r a)).sum:ℕ):ℝ)/10^12 := by
  induction bs generalizing start with
  | nil =>
    have hh : start=stop := of_decide_eq_true he
    simp [hh]
  | cons b bs ih =>
    obtain ⟨hhead,hnext⟩ := Bool.and_eq_true_iff.mp he
    obtain ⟨hstart,hl,hh⟩ := of_decide_eq_true hhead
    obtain ⟨hb,hs⟩ := Bool.and_eq_true_iff.mp hc
    have h₁ := appendBlock P hP ds ha b hl hh hb
    have h₂ := ih b.hi hnext hs
    rw [hstart]
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    linarith only [h₁,h₂]

private theorem initial_prefix (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (r : Row) (start : ℕ)
    (hs : (start:ℝ)-1 ≤ exp (r.u:ℝ)) : prefixCost P r start = 0 := by
  apply sum_eq_zero
  intro p hp
  by_cases hn : p < start
  · have hn' : (p:ℝ)+1 ≤ start := by exact_mod_cast (show p+1≤start by omega)
    have hh : (p:ℝ) ≤ (start:ℝ)-1 := by linarith
    have hlog := (Real.log_le_iff_le_exp (by exact_mod_cast (hP p hp).pos)).mpr (hh.trans hs)
    simp [hn,rowTerm,not_lt_of_ge hlog]
  · simp [hn]

private theorem terminal_prefix (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (r : Row) (stop : ℕ)
    (hs : exp (r.w:ℝ) < stop) : primeRowSum P r = prefixCost P r stop := by
  unfold primeRowSum prefixCost
  apply sum_congr rfl
  intro p hp
  by_cases hn : p < stop
  · simp [hn,rowTerm]
  · have hh : (stop:ℝ) ≤ p := by exact_mod_cast le_of_not_gt hn
    have hlog := (Real.lt_log_iff_exp_lt (by exact_mod_cast (hP p hp).pos)).mpr (hs.trans_le hh)
    simp [hn,not_le_of_gt hlog]

private theorem reciprocal_tail (P : Finset ℕ) (stop : ℕ) (hs : 2 ≤ stop) :
    ∑ p ∈ P.filter (fun p => stop≤p), 1/((p:ℝ)*(p-1)) ≤ 1/((stop:ℝ)-1) := by
  have hstop : 1 < (stop:ℝ) := by exact_mod_cast (show 1<stop by omega)
  have htel (n : ℕ) :
      (∑ p ∈ Finset.Ico stop (stop+n), 1/((p:ℝ)*(p-1))) =
      1/((stop:ℝ)-1)-1/((stop+n:ℕ)-1:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc,Finset.sum_Ico_succ_top (by omega : stop≤stop+n),ih]
      push_cast
      have hn : 1 < (stop:ℝ)+n := by linarith [Nat.cast_nonneg (α:=ℝ) n]
      have step (x : ℝ) (hx : 1 < x) : 1/(x*(x-1)) = 1/(x-1) - 1/x := by
        field_simp [sub_ne_zero.mpr hx.ne', (zero_lt_one.trans hx).ne']
        ring
      rw [step _ hn, show (stop:ℝ)+n+1-1 = stop+n by ring]
      ring
  let n := P.sup id+1
  have hsub : P.filter (fun p => stop≤p) ⊆ Finset.Ico stop (stop+n) := by
    intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    have hl : p ≤ P.sup id := Finset.le_sup (f:=id) h
    exact Finset.mem_Ico.mpr ⟨hp,by dsimp [n]; omega⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/((p:ℝ)*(p-1))) hsub
    (fun p hp _ => by
      have hh : (stop:ℝ) ≤ p := by exact_mod_cast (Finset.mem_Ico.mp hp).1
      exact div_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (by linarith)))
  rw [htel] at h
  push_cast at h
  exact h.trans (sub_le_self _ (one_div_nonneg.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])))

private theorem sampled_tail (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {r a} (ha : FeesValid r a)
    (hj : r.j=2) (hsampled : r.sampled=true) (hA : (a.A:ℝ) ≤ 120) (stop : ℕ) (hs : 2 ≤ stop) :
    primeRowSum P r ≤ prefixCost P r stop + 120/((stop:ℝ)-1) := by
  have hpoint (p : ℕ) (hp : p ∈ P) (hstop : stop ≤ p) :
      rowTerm r p ≤ 120*(1/((p:ℝ)*(p-1))) := by
    have hp' : (1:ℝ) < p := by exact_mod_cast (hP _ hp).one_lt
    have hd : 0 < (p:ℝ)*(p-1) := mul_pos (by positivity) (by linarith)
    unfold rowTerm
    split_ifs with h
    · rw [weight_per_prime p (hP _ hp) r.j ha.j r.coeff,hj,Nat.totient_prime_pow_succ (hP _ hp) 1]
      simp only [pow_one,Nat.cast_mul,Nat.cast_sub (hP _ hp).one_le,Nat.cast_one]
      have hC : r.coeff.C=0 := by simp [Row.coeff,hsampled,oddMultiples]
      have hD : r.coeff.D=0 := by simp [Row.coeff,hsampled,oddMultiples]
      simp only [hC,hD,zero_mul,add_zero]
      rw [←div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right (ha.A.2.trans hA) hd.le
    · positivity
  have hsum : primeRowSum P r = prefixCost P r stop +
      ∑ p ∈ P.filter (fun p => stop≤p), rowTerm r p := by
    unfold primeRowSum prefixCost
    rw [sum_filter,←sum_add_distrib]
    exact sum_congr rfl fun p _ => by
      by_cases h : p < stop <;> simp [rowTerm,h,le_of_not_gt,not_le_of_gt]
  rw [hsum]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ p ∈ P.filter (fun p => stop≤p), 120*(1/((p:ℝ)*(p-1))) :=
      sum_le_sum fun p hp => hpoint p (mem_filter.mp hp).1 (mem_filter.mp hp).2
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (reciprocal_tail P stop hs) (by norm_num : (0:ℝ)≤120)

structure RowPlan where
  start : ℕ
  stop : ℕ
  fees : FeeBounds
  blocks : List PrimeBlock
  tail : Bool
  units : ℕ

private def feePass {x : ℝ} (b : Bound x) (q : ℚ) :=
  b.valid && decide (0≤b.lo ∧ b.hi≤q)
private theorem feePass_sound {x : ℝ} (b : Bound x) (q : ℚ) (h : feePass b q = true) :
    0 ≤ x ∧ x ≤ (q:ℝ) := by
  obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hl,hu⟩ := of_decide_eq_true hh
  obtain ⟨ha,hb⟩ := b.sound hc
  exact ⟨(show (0:ℝ) ≤ b.lo by exact_mod_cast hl).trans ha,hb.trans (Rat.cast_le.mpr hu)⟩

def feesCheck (r : Row) (a : FeeBounds) :=
  decide ((r.j=1 ∨ r.j=2) ∧ 0≤r.w) && feePass (rowBounds r).A a.A &&
    feePass (rowBounds r).C a.C && feePass (rowBounds r).D a.D

private theorem feesCheck_sound {r a} (h : feesCheck r a = true) : FeesValid r a := by
  simp only [feesCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hj,hw⟩,hA⟩,hC⟩,hD⟩ := h
  exact ⟨hj,feePass_sound _ _ hA,feePass_sound _ _ hC,feePass_sound _ _ hD,by exact_mod_cast hw⟩

private def terminalCheck (r : Row) (pl : RowPlan) :=
  if pl.tail then decide (r.j=2 ∧ r.sampled=true ∧ pl.fees.A≤120 ∧ 2≤pl.stop)
  else let e := Bound.exponential r.w
       e.valid && decide (e.hi < pl.stop)

def planCheck (r : Row) (pl : RowPlan) : Bool :=
  feesCheck r pl.fees && adjacent pl.start pl.stop pl.blocks &&
  (Bound.exponential r.u).valid && decide ((pl.start:ℚ)-1 ≤ (Bound.exponential r.u).lo) &&
  terminalCheck r pl &&
  decide (((((pl.blocks.map (feeUnits r pl.fees)).sum:ℕ):ℚ))/10^12 +
    (if pl.tail then (120:ℚ)/(pl.stop-1) else 0) ≤ (pl.units:ℚ)/10^12)

theorem primeRowSum_of_plan (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (ds : List ℕ)
    (r : Row) (pl : RowPlan) (h : planCheck r pl = true)
    (hblocks : pl.blocks.all (blockCheck ds) = true) :
    primeRowSum P r ≤ (pl.units:ℝ)/10^12 := by
  simp only [planCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hf,hadj⟩,he⟩,hl⟩,ht⟩,hbudget⟩ := h
  have ha := feesCheck_sound hf
  have hl' : (pl.start:ℝ)-1 ≤ ((Bound.exponential r.u).lo:ℝ) := by exact_mod_cast hl
  have hs := initial_prefix P hP r pl.start (hl'.trans ((Bound.exponential r.u).sound he).1)
  have hb := chain_bound P hP ds ha pl.start pl.stop pl.blocks hadj hblocks
  rw [hs,zero_add] at hb
  by_cases htail : pl.tail=true
  · simp only [terminalCheck,htail,Bool.true_eq,ite_true,decide_eq_true_eq] at ht
    obtain ⟨hj,hsa,hA,hstop⟩ := ht
    have hz := sampled_tail P hP ha hj hsa (by exact_mod_cast hA) pl.stop hstop
    simp only [htail,Bool.true_eq,ite_true] at hbudget
    have hreal := (Rat.cast_le (K:=ℝ)).mpr hbudget
    simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_add,Rat.cast_sub,Rat.cast_one] at hreal
    linarith only [hb,hz,hreal]
  · have hn : pl.tail=false := Bool.eq_false_of_not_eq_true htail
    simp only [terminalCheck,hn,Bool.false_eq_true,ite_false,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨hew,hstop⟩ := ht
    have hh : exp (r.w:ℝ) < pl.stop := ((Bound.exponential r.w).sound hew).2.trans_lt (by exact_mod_cast hstop)
    rw [terminal_prefix P hP r _ hh]
    simp only [hn,Bool.false_eq_true,ite_false,add_zero] at hbudget
    have hreal := (Rat.cast_le (K:=ℝ)).mpr hbudget
    simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] at hreal
    exact hb.trans hreal

end
end ChenSections.LowerRowProof
