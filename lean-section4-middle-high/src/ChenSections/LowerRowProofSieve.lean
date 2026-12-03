import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace ChenSections.LowerRowProof.Sieve
open Finset

/-- A binary word with set bits at 0,q,...,(2^k-1)q. -/
def stride (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let x := stride q k; x ||| (x <<< (q*2^k))

private theorem stride_dvd (q k i : ℕ) (h : (stride q k).testBit i = true) : q ∣ i := by
  induction k generalizing i with
  | zero =>
    have hi : i = 0 := by
      by_contra hn
      have he := Nat.testBit_two_pow_of_ne (n:=0) (m:=i) (Ne.symm hn)
      simp [stride,he] at h
    simp [hi]
  | succ k ih =>
    simp only [stride,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h | ⟨hle,h⟩
    · exact ih _ h
    · simpa [Nat.sub_add_cancel hle] using dvd_add (ih _ h) (dvd_mul_right q (2^k))

private def offset (lo q : ℕ) := if lo%q=0 then 0 else q-lo%q
private theorem offset_dvd {lo q : ℕ} (hq : 0 < q) : q ∣ lo + offset lo q := by
  unfold offset
  by_cases h : lo%q=0
  · simpa [h] using Nat.dvd_of_mod_eq_zero h
  · rw [if_neg h]
    refine ⟨lo/q+1,?_⟩
    have hbase := Nat.mod_add_div lo q
    have hlt := Nat.mod_lt lo hq
    rw [Nat.mul_add,Nat.mul_one]
    omega

def marks (lo width : ℕ) : List ℕ → ℕ
  | [] => 0
  | q::qs =>
    let word := if 2 ≤ q ∧ q < lo then
      stride q (Nat.log2 (width/q+1)+1) <<< (offset lo q) else 0
    word ||| marks lo width qs

private theorem marks_sound (lo width i : ℕ) (ds : List ℕ)
    (hp : (lo+i).Prime) : (marks lo width ds).testBit i = false := by
  induction ds with
  | nil => simp [marks]
  | cons q qs ih =>
    simp only [marks,Nat.testBit_or,ih,Bool.or_false]
    by_cases h : 2 ≤ q ∧ q < lo
    · rw [if_pos h,Nat.testBit_shiftLeft]
      by_contra! e
      obtain ⟨hoff,hbit⟩ := Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false e)
      have hd := stride_dvd q _ _ hbit
      have he : offset lo q ≤ i := of_decide_eq_true hoff
      have hdiv : q ∣ lo+i := by
        convert dvd_add (offset_dvd (lo:=lo) (by omega : 0<q)) hd using 1 <;> omega
      rcases hp.eq_one_or_self_of_dvd q hdiv with e|e <;> omega
    · simp [h]

def candidates (lo width : ℕ) (ds : List ℕ) : ℕ :=
  ((1 <<< width)-1) ^^^ (marks lo width ds % (1 <<< width))

theorem testBit_candidates (lo width i : ℕ) (ds : List ℕ)
    (hi : i < width) (hp : (lo+i).Prime) :
    (candidates lo width ds).testBit i = true := by
  simp [candidates,Nat.shiftLeft_eq,Nat.testBit_mod_two_pow,hi,marks_sound lo width i ds hp]

/-- Strip the highest remaining bit at each step. The witness is an upper
bound on the number of candidates, so a sieve need only mark composites. -/
def strip : ℕ → ℕ → ℕ
  | 0,x => x
  | n+1,x => strip n (x - (1 <<< x.log2))

theorem card_le_of_strip (s : Finset ℕ) (x n : ℕ) (h : strip n x = 0)
    (hb : ∀ i ∈ s, x.testBit i = true) : s.card ≤ n := by
  induction n generalizing x s with
  | zero =>
    change x=0 at h
    subst x
    have hs : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => by simpa using hb i hi)
    simp [hs]
  | succ n ih =>
    by_cases hx : x=0
    · subst x
      have hs : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => by simpa using hb i hi)
      simp [hs]
    · let d := x.log2
      have hl : 2^d ≤ x := Nat.log2_self_le hx
      have hu : x < 2^(d+1) := Nat.lt_log2_self
      have hbit (i : ℕ) (hi : i ∈ s.erase d) : (x - (1 <<< d)).testBit i = true := by
        obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
        have hpow := Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr (hb i hmem))
        have hid : i < d := by
          by_contra! hnot
          have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show d+1 ≤ i by omega)
          omega
        rw [Nat.shiftLeft_eq,one_mul]
        have hh := Nat.testBit_two_pow_add_gt hid (x-2^d)
        rw [Nat.add_sub_of_le hl] at hh
        exact hh ▸ hb i hmem
      have hh := ih (s.erase d) (x - (1 <<< d)) h hbit
      by_cases hm : d∈s
      · have hc := Finset.card_erase_add_one hm
        omega
      · simpa [Finset.erase_eq_of_notMem hm] using hh.trans (Nat.le_succ n)

theorem primes_card_le (ds : List ℕ) (lo width count : ℕ)
    (h : strip count (candidates lo width ds) = 0) :
    ((range width).filter (fun i => (lo+i).Prime)).card ≤ count := by
  apply card_le_of_strip _ _ _ h
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
  exact testBit_candidates lo width i ds (mem_range.mp h₁) h₂

/-- Each byte gives the number of zero bits before the next possible prime.
The coverage check is an equality of binary integers. -/
def gapWord : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,code => let gap := code%256
    (1 <<< gap) ||| (gapWord n (code/256) <<< (gap+1))

theorem card_le_of_gapWord (s : Finset ℕ) (n code : ℕ)
    (hb : ∀ i ∈ s, (gapWord n code).testBit i = true) : s.card ≤ n := by
  induction n generalizing s code with
  | zero =>
    have hs : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => by simpa [gapWord] using hb i hi)
    simp [hs]
  | succ n ih =>
    let g := code%256
    let t := s.erase g
    have hbit (i : ℕ) (hi : i ∈ t) : g+1 ≤ i ∧
        (gapWord n (code/256)).testBit (i-(g+1)) = true := by
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
      have h := hb i hmem
      have hz : (1 <<< g).testBit i = false := by
        rw [Nat.shiftLeft_eq,one_mul]
        exact Nat.testBit_two_pow_of_ne hne.symm
      change ((1 <<< g) ||| (gapWord n (code/256) <<< (g+1))).testBit i = true at h
      simpa only [Nat.testBit_or,hz,Bool.false_or,Nat.testBit_shiftLeft,
        Bool.and_eq_true,decide_eq_true_eq] using h
    have hinj : Set.InjOn (fun p => p-(g+1)) (t:Set ℕ) := by
      intro p hp q hq he
      have hl := (hbit p hp).1
      have hr := (hbit q hq).1
      dsimp at he
      omega
    have hcard := ih (t.image (fun p => p-(g+1))) (code/256) (by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact (hbit i hi).2)
    rw [card_image_of_injOn hinj] at hcard
    by_cases hm : g ∈ s
    · have hlen := Finset.card_erase_add_one hm
      dsimp [t] at hcard
      omega
    · simpa [t,Finset.erase_eq_of_notMem hm] using hcard.trans (Nat.le_succ n)

theorem primes_card_le_of_gapWord (ds : List ℕ) (lo width count code : ℕ)
    (h : candidates lo width ds = gapWord count code) :
    ((range width).filter (fun i => (lo+i).Prime)).card ≤ count := by
  apply card_le_of_gapWord _ count code
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
  exact h ▸ testBit_candidates lo width i ds (mem_range.mp h₁) h₂

end ChenSections.LowerRowProof.Sieve

namespace ChenSections.LowerRowProof

structure PrimeBlock where
  lo : ℕ
  hi : ℕ
  count : ℕ
  gaps : ℕ
  deriving DecidableEq

def blockCheck (ds : List ℕ) (b : PrimeBlock) : Bool :=
  decide (Sieve.candidates b.lo (b.hi-b.lo) ds = Sieve.gapWord b.count b.gaps)

end ChenSections.LowerRowProof
