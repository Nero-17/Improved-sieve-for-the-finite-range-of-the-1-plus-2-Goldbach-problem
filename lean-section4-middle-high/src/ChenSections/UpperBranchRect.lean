import ChenSections.UpperSupport
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The actual geometric switch, with arbitrary signs of N−qn in an
enlarged rectangle. Modulus columns are defined by congruences. -/
namespace ChenSections.UpperBranchRect
open Real Finset UpperSupport
open scoped Classical

noncomputable def rectPairs (N : ℕ) (Z Y y : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((range N) ×ˢ (range N)).filter fun v =>
    v.1.Prime ∧ Z ≤ (v.1:ℝ) ∧ (v.1:ℝ) < Y ∧ (v.2:ℝ) ≤ N/Z ∧
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ y ≤ (r:ℝ) ∧ r ≤ s ∧ v.2=r*s

noncomputable def blockIndex (z : ℝ) (q : ℕ) : ℕ := ⌊log ((q:ℝ)/z)/log 1.0001⌋₊
noncomputable def blockStart (z : ℝ) (i : ℕ) : ℝ := z*exp ((i:ℝ)*log 1.0001)
noncomputable def blockEnd (z y : ℝ) (i : ℕ) : ℝ := min (1.0001 * blockStart z i) y

theorem block_contains {z y : ℝ} {q : ℕ} (hz : 0 < z) (hlo : z ≤ q) (hhi : (q:ℝ) < y) :
    blockStart z (blockIndex z q) ≤ (q:ℝ) ∧ (q:ℝ) < blockEnd z y (blockIndex z q) := by
  have hq : 0 < (q:ℝ) := hz.trans_le hlo
  have hlog : 0 < log 1.0001 := log_pos (by norm_num)
  have hratio : 1 ≤ (q:ℝ)/z := (le_div_iff₀ hz).mpr (by linarith)
  have hfloor := Nat.floor_le (div_nonneg (log_nonneg hratio) hlog.le)
  have hceil := Nat.lt_floor_add_one (log ((q:ℝ)/z)/log 1.0001)
  change (blockIndex z q:ℝ) ≤ _ at hfloor
  change _ < (blockIndex z q:ℝ) + 1 at hceil
  have ha := exp_le_exp.mpr ((le_div_iff₀ hlog).mp hfloor)
  have hb := exp_lt_exp.mpr ((div_lt_iff₀ hlog).mp hceil)
  rw [exp_log (div_pos hq hz)] at ha hb
  rw [add_mul,one_mul,exp_add,exp_log (by norm_num)] at hb
  constructor
  · unfold blockStart
    simpa only [mul_comm z] using (le_div_iff₀ hz).mp ha
  · apply lt_min _ hhi
    unfold blockStart
    calc
      (q:ℝ) < (exp ((blockIndex z q:ℝ)*log 1.0001)*1.0001)*z := (div_lt_iff₀ hz).mp hb
      _ = _ := by ring

private theorem ordered_products_eq {r s r' s' : ℕ}
    (hr : r.Prime) (_hs : s.Prime) (hr' : r'.Prime) (hs' : s'.Prime)
    (hrs : r ≤ s) (hrs' : r' ≤ s') (he : r*s=r'*s') : r=r' ∧ s=s' := by
  have hd : r ∣ r'*s' := he ▸ dvd_mul_right r s
  rcases hr.dvd_mul.mp hd with ha | hb
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hr').mp ha
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hr.pos he⟩
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hs').mp hb
    rw [mul_comm r' r] at he
    have h' := Nat.eq_of_mul_eq_mul_left hr.pos he
    omega

/-- The strict sieve on potentially negative complements N−qn. -/
def rectKeep (N : ℕ) (P : Finset ℕ) (v : ℕ × ℕ) : Prop :=
  ∀ p ∈ P, ¬Nat.ModEq p (v.1*v.2) N

noncomputable def rectSifted (N : ℕ) (Z Y y : ℝ) (P : Finset ℕ) :=
  (rectPairs N Z Y y).filter (rectKeep N P)

noncomputable def rectColumn (N : ℕ) (Z Y y : ℝ) (d : ℕ) :=
  (rectPairs N Z Y y).filter (fun v => Nat.ModEq d (v.1*v.2) N)

noncomputable def occupied (N : ℕ) (z y : ℝ) : Finset ℕ :=
  (mediumPrimes N z y).image (blockIndex z)

/-- Enlarge all switched triples into geometric rectangles. Prime
factorization ensures that replacing the ordered pair (r,s) by rs
preserves multiplicity at fixed q, including the case r=s. -/
theorem switch_into_rectangles (N : ℕ) {z y : ℝ} (hz : 0 < z) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) < y ∧ ¬p ∣ N) :
    (siftedSwitchedTriples N z y).card ≤ ∑ i ∈ occupied N z y,
      (rectSifted N (blockStart z i) (blockEnd z y i) y P).card := by
  classical
  rw [← Finset.card_sigma]
  let encode (t : ℕ × ℕ × ℕ) : (i : ℕ) × (ℕ × ℕ) :=
    ⟨blockIndex z t.1,t.1,t.2.1*t.2.2⟩
  apply Finset.card_le_card_of_injOn encode
  · rintro ⟨q,r,s⟩ ht
    obtain ⟨hdom,hq,hr,hs,hqz,hqy,hry,hrs,hprod,hcop,hkeep⟩ := Finset.mem_filter.mp ht
    obtain ⟨hqN,_⟩ := Finset.mem_product.mp hdom
    have hm : q ∈ mediumPrimes N z y := Finset.mem_filter.mpr ⟨hqN,hq,hqz,hqy⟩
    have hrpos := hr.pos
    have hspos := hs.pos
    have hqp := hq.pos
    change q*r*s < N at hprod
    have hn : r*s < N := by nlinarith [Nat.one_le_iff_ne_zero.mpr hqp.ne',Nat.mul_le_mul_right (r*s) (show 1≤q by omega)]
    have hblk := block_contains hz hqz hqy
    have hZ : 0 < blockStart z (blockIndex z q) := mul_pos hz (exp_pos _)
    have hnr : (↑(r*s) : ℝ) ≤ N/blockStart z (blockIndex z q) := by
      apply (le_div_iff₀ hZ).mpr
      calc
        _ ≤ (r*s:ℕ)*(q:ℝ) := mul_le_mul_of_nonneg_left hblk.1 (by positivity)
        _ ≤ _ := by exact_mod_cast (show (r*s)*q ≤ N by nlinarith)
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_image.mpr ⟨q,hm,rfl⟩,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr ⟨hqN,Finset.mem_range.mpr hn⟩,hq,hblk.1,hblk.2,hnr,r,s,hr,hs,hry,hrs,rfl⟩
    · intro p hp hcong
      obtain ⟨hpr,hpy,hnd⟩ := hP p hp
      change Nat.ModEq p (q*(r*s)) N at hcong
      rw [←Nat.mul_assoc] at hcong
      have hdiv := (Nat.modEq_iff_dvd' hprod.le).mp hcong
      rcases hkeep p (Nat.mem_primeFactors.mpr ⟨hpr,hdiv,(Nat.sub_pos_of_lt hprod).ne'⟩) with a|a
      · exact hnd a
      · exact (not_lt_of_ge a) hpy
  · rintro ⟨q,r,s⟩ ht ⟨q',r',s'⟩ ht' he
    obtain ⟨_,_,hr,hs,_,_,_,hrs,_⟩ := Finset.mem_filter.mp ht
    obtain ⟨_,_,hr',hs',_,_,_,hrs',_⟩ := Finset.mem_filter.mp ht'
    have same := congrArg (fun t : (i : ℕ) × (ℕ × ℕ) => t.2) he
    have hq := congrArg Prod.fst same
    have hn := congrArg Prod.snd same
    change q=q' at hq
    change r*s=r'*s' at hn
    obtain ⟨rfl,rfl⟩ := ordered_products_eq hr hs hr' hs' hrs hrs' hn
    subst q'
    rfl


/-- The number of occupied, half-open geometric blocks on the paper's
half-line. Empty blocks cost nothing in the summed remainder. -/
theorem occupied_card (N : ℕ) (L : ℝ) (hL : 4600 ≤ L) :
    ((occupied N (exp (0.089*L)) (exp (L/3))).card:ℝ) ≤ L/log 1.0001 := by
  classical
  have he : 0 < log 1.0001 := log_pos (by norm_num)
  have he₁ : log 1.0001 ≤ 0.0001 := by
    have := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.0001)
    linarith
  let H := ⌊L/log 1.0001⌋₊
  have hi (i : ℕ) (hi : i ∈ occupied N (exp (0.089*L)) (exp (L/3))) : i+1 ≤ H := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨_,_,hz,hy⟩ := Finset.mem_filter.mp hq
    have hq₀ : 0 < (q:ℝ) := (exp_pos _).trans_le hz
    have hx := log_lt_log hq₀ hy
    rw [log_exp] at hx
    have hstart : 1 ≤ (q:ℝ)/exp (0.089*L) := (le_div_iff₀ (exp_pos _)).mpr (by simpa using hz)
    have hfloor := Nat.floor_le (div_nonneg (log_nonneg hstart) he.le)
    change (blockIndex _ q:ℝ) ≤ _ at hfloor
    rw [log_div hq₀.ne' (exp_pos _).ne',log_exp] at hfloor
    have hs := (le_div_iff₀ he).mp hfloor
    apply Nat.le_floor
    push_cast
    apply (le_div_iff₀ he).mpr
    nlinarith
  have hc : (occupied N (exp (0.089*L)) (exp (L/3))).card ≤ H := by
    have hmap : Set.MapsTo Nat.succ (↑(occupied N (exp (0.089*L)) (exp (L/3)))) (↑(Icc 1 H)) :=
      fun i h => Finset.mem_Icc.mpr ⟨by omega,hi i h⟩
    simpa [Nat.card_Icc] using Finset.card_le_card_of_injOn _ hmap Nat.succ_injective.injOn
  exact (show ((occupied N (exp (0.089*L)) (exp (L/3))).card:ℝ) ≤ H by exact_mod_cast hc).trans
    (Nat.floor_le (div_nonneg (by linarith) he.le))

/-- W=(N/Z)Y is bounded above by the small block expansion. -/
theorem block_area {N z y : ℝ} (hN : 0 ≤ N) (hz : 0 < z) (i : ℕ) :
    N/blockStart z i * blockEnd z y i ≤ 1.0001*N := by
  have hZ : 0 < blockStart z i := mul_pos hz (exp_pos _)
  calc
    _ ≤ N/blockStart z i * (1.0001*blockStart z i) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (div_nonneg hN hZ.le)
    _ = _ := by field_simp

end ChenSections.UpperBranchRect

