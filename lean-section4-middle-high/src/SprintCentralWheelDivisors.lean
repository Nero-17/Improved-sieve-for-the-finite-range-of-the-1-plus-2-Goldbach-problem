import SprintCentralWheelPrefix
import SprintTailOrdinaryWheelMass

namespace UnifiedSievePilot

open Finset
open scoped Classical

def centralWheelIndices (upto : ℕ) : Finset ℕ := (range (upto + 1)).filter (fun m => m.Coprime 30)

private theorem centralWheelIndices_mem {n upto : ℕ} :
    n ∈ centralWheelIndices upto ↔ n ≤ upto ∧ n.Coprime 30 := by
  simp [centralWheelIndices, Nat.lt_succ_iff]

def centralWheelDivisorsBound (upto : ℕ) : ℕ :=
  (∑ p ∈ (centralWheelIndices upto.sqrt).filter (fun p => 5 < p), centralWheelIndexSum (upto / p)) +
    ∑ q ∈ centralWheelIndices upto.sqrt, q * (centralWheelCount (upto / q) - centralWheelCount upto.sqrt)

private theorem centralWheelIndices_sdiff_card (upto lower : ℕ) :
    ((centralWheelIndices upto) \ centralWheelIndices lower).card =
      centralWheelCount upto - centralWheelCount lower := by
  by_cases large : lower ≤ upto
  · have inBoth : centralWheelIndices lower ⊆ centralWheelIndices upto := by
      intro n hn
      obtain ⟨range, coprime⟩ := centralWheelIndices_mem.mp hn
      exact centralWheelIndices_mem.mpr ⟨range.trans large, coprime⟩
    rw [Finset.card_sdiff_of_subset inBoth]
    exact congrArg₂ (· - ·) (centralWheelPrefix_exact upto).1 (centralWheelPrefix_exact lower).1
  · have inBoth : centralWheelIndices upto ⊆ centralWheelIndices lower := by
      intro n hn
      obtain ⟨range, coprime⟩ := centralWheelIndices_mem.mp hn
      exact centralWheelIndices_mem.mpr ⟨range.trans (Nat.le_of_lt (lt_of_not_ge large)), coprime⟩
    rw [Finset.sdiff_eq_empty_iff_subset.mpr inBoth, card_empty]
    have order := card_le_card inBoth
    change ((range (upto + 1)).filter (fun m => m.Coprime 30)).card ≤
      ((range (lower + 1)).filter (fun m => m.Coprime 30)).card at order
    rw [(centralWheelPrefix_exact upto).1, (centralWheelPrefix_exact lower).1] at order
    exact (Nat.sub_eq_zero_of_le order).symm

private theorem centralSmallPrime_dvd30 : ∀ p : Fin 6, p.val.Prime → p.val ∣ 30 := by
  decide +kernel

theorem centralWheelLargePrime {m p : ℕ} (coprime : m.Coprime 30) (factor : p ∈ m.primeFactors) :
    5 < p := by
  by_contra! smaller
  obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp factor
  have head := centralSmallPrime_dvd30 ⟨p, by omega⟩ prime
  have bad := Nat.dvd_gcd divides head
  rw [coprime.gcd_eq_one] at bad
  exact prime.not_dvd_one bad

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
/-- Group the permitted divisor products at the square root of the cutoff. -/
theorem centralWheelDivisors_le {upto : ℕ} {support : Finset ℕ}
    (included : support ⊆ centralWheelIndices upto) :
    (∑ m ∈ support, ∑ p ∈ m.primeFactors, (m / p : ℕ)) ≤ centralWheelDivisorsBound upto := by
  let physical := support.sigma Nat.primeFactors
  let low := physical.filter (fun z => z.2 ≤ upto.sqrt)
  let high := physical.filter (fun z => ¬z.2 ≤ upto.sqrt)
  let cost (z : Σ _ : ℕ, ℕ) := z.1 / z.2
  let lowTarget := ((centralWheelIndices upto.sqrt).filter (fun p => 5 < p)).sigma
    (fun p => centralWheelIndices (upto / p))
  let highTarget := (centralWheelIndices upto.sqrt).sigma
    (fun q => (centralWheelIndices (upto / q)) \ centralWheelIndices upto.sqrt)
  have data (z : Σ _ : ℕ, ℕ) (member : z ∈ physical) :
      z.1 ≤ upto ∧ z.1.Coprime 30 ∧ z.2.Prime ∧ z.2 ∣ z.1 := by
    obtain ⟨inside, factor⟩ := mem_sigma.mp member
    obtain ⟨within, coprime⟩ := centralWheelIndices_mem.mp (included inside)
    obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp factor
    exact ⟨within,coprime,prime,divides⟩
  have product (z : Σ _ : ℕ, ℕ) (member : z ∈ physical) : cost z * z.2 = z.1 :=
    Nat.div_mul_cancel (data z member).2.2.2
  have quotientCoprime (z : Σ _ : ℕ, ℕ) (member : z ∈ physical) : (cost z).Coprime 30 :=
    (data z member).2.1.coprime_dvd_left ⟨z.2, (product z member).symm⟩
  have primeCoprime (z : Σ _ : ℕ, ℕ) (member : z ∈ physical) : z.2.Coprime 30 :=
    (data z member).2.1.coprime_dvd_left (data z member).2.2.2
  let lowMap (z : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨z.2, cost z⟩
  let highMap (z : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨cost z, z.2⟩
  have recover (f g : Σ _ : ℕ, ℕ) (fMem : f ∈ physical) (gMem : g ∈ physical)
      (sameQuotient : cost f = cost g) (samePrime : f.2 = g.2) : f = g := by
    have sameInteger : f.1 = g.1 := by rw [← product f fMem, ← product g gMem, sameQuotient, samePrime]
    cases f
    cases g
    simp_all
  have lowInject : Set.InjOn lowMap low := by
    intro f fMem g gMem eq
    exact recover f g (mem_filter.mp fMem).1 (mem_filter.mp gMem).1
      (congrArg (fun z : Σ _ : ℕ, ℕ => z.2) eq) (congrArg Sigma.fst eq)
  have highInject : Set.InjOn highMap high := by
    intro f fMem g gMem eq
    have sameQuotient : (highMap f).1 = (highMap g).1 := congrArg Sigma.fst eq
    have samePrime : (highMap f).2 = (highMap g).2 := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) eq
    exact recover f g (mem_filter.mp fMem).1 (mem_filter.mp gMem).1
      sameQuotient samePrime
  have lowIncluded : low.image lowMap ⊆ lowTarget := by
    intro w member
    obtain ⟨z, inside, rfl⟩ := mem_image.mp member
    obtain ⟨zMem, small⟩ := mem_filter.mp inside
    have facts := data z zMem
    have quotientLe : cost z ≤ upto / z.2 := Nat.div_le_div_right facts.1
    have primeLarge := centralWheelLargePrime facts.2.1 (mem_sigma.mp zMem).2
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨centralWheelIndices_mem.mpr ⟨small,primeCoprime z zMem⟩, primeLarge⟩,
      centralWheelIndices_mem.mpr ⟨quotientLe,quotientCoprime z zMem⟩⟩
  have highIncluded : high.image highMap ⊆ highTarget := by
    intro w member
    obtain ⟨z, inside, rfl⟩ := mem_image.mp member
    obtain ⟨zMem, above⟩ := mem_filter.mp inside
    have facts := data z zMem
    have zPower : cost z * z.2 ≤ upto := (product z zMem).le.trans facts.1
    have quotientLe : cost z ≤ upto.sqrt := by
      by_contra! greater
      have huge : (upto.sqrt + 1) * (upto.sqrt + 1) ≤ cost z * z.2 :=
        Nat.mul_le_mul (by omega) (by omega)
      have outside : upto < (upto.sqrt + 1) * (upto.sqrt + 1) := by
        simpa only [pow_two, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt upto
      exact outside.not_ge (huge.trans zPower)
    have quotientPos : 0 < cost z := by
      have coprime := quotientCoprime z zMem
      by_contra! zero
      have equal : cost z = 0 := by omega
      rw [equal] at coprime
      exact (by decide : ¬Nat.Coprime 0 30) coprime
    have primeBelow : z.2 ≤ upto / cost z := by
      apply (Nat.le_div_iff_mul_le quotientPos).mpr
      rw [mul_comm, product z zMem]
      exact facts.1
    exact mem_sigma.mpr ⟨centralWheelIndices_mem.mpr ⟨quotientLe,quotientCoprime z zMem⟩,
      mem_sdiff.mpr ⟨centralWheelIndices_mem.mpr ⟨primeBelow,primeCoprime z zMem⟩,
        fun below => above (centralWheelIndices_mem.mp below).1⟩⟩
  have reindex : (∑ z ∈ physical, cost z) =
      ∑ m ∈ support, ∑ p ∈ m.primeFactors, (m / p : ℕ) := by
    unfold physical
    rw [sum_sigma] <;> rfl
  rw [← reindex]
  rw [← sum_filter_add_sum_filter_not physical (fun z => z.2 ≤ upto.sqrt) cost]
  apply add_le_add
  · change (∑ z ∈ low, cost z) ≤ _
    calc
      _ = ∑ z ∈ low.image lowMap, z.2 := (sum_image lowInject).symm
      _ ≤ ∑ z ∈ lowTarget, z.2 := sum_le_sum_of_subset_of_nonneg lowIncluded fun _ _ _ => Nat.zero_le _
      _ = _ := by
        unfold lowTarget
        rw [sum_sigma]
        exact sum_congr rfl fun prime _ => (centralWheelPrefix_exact (upto / prime)).2
  · change (∑ z ∈ high, cost z) ≤ _
    calc
      _ = ∑ z ∈ high.image highMap, z.1 := (sum_image highInject).symm
      _ ≤ ∑ z ∈ highTarget, z.1 := sum_le_sum_of_subset_of_nonneg highIncluded fun _ _ _ => Nat.zero_le _
      _ = _ := by
        unfold highTarget
        rw [sum_sigma]
        apply sum_congr rfl
        intro q _
        rw [sum_const, nsmul_eq_mul, centralWheelIndices_sdiff_card, mul_comm] <;> rfl

#print axioms centralWheelDivisors_le

end UnifiedSievePilot
