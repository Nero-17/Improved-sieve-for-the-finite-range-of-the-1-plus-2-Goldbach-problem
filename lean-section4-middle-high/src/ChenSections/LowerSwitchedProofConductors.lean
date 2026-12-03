import ChenSections.LowerSwitchedProofProjection
import ChenSections.SquarefreeCharacters

/-! Regrouping the actual switched divisibility tests into primitive conductors. -/

namespace ChenSections.LowerSwitchedProofConductors

open LowerSwitchedProof LowerSwitchedProofCharacters LowerSwitchedProofProjection
open SquarefreeCharacters
open scoped Classical BigOperators
noncomputable section

private def primeResidue (N n p : ℕ) : ℂ := if p ∣ N-n then 1 else 0

private def primitiveFactor (N n p : ℕ) : ℂ := ((p:ℂ)-1) * primeResidue N n p - 1

private theorem character_branch {p N n : ℕ} (hn : n ≤ N) :
    ((p:ℤ) ∣ (n:ℤ) - (N:ℤ)) ↔ p ∣ N-n := by
  rw [←dvd_neg, neg_sub,←Int.natCast_sub hn]
  exact_mod_cast Iff.rfl

theorem squarefree_modulus (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (modulus s) := by
  induction s using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p s hp ih =>
    have hpr := hs p (Finset.mem_insert_self p s)
    have hrest := fun q (hq : q ∈ s) => hs q (Finset.mem_insert_of_mem hq)
    have hc : p.Coprime (modulus s) := by
      exact Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes hpr (hrest q hq)).mpr (fun he => hp (he ▸ hq))
    rw [show modulus (insert p s) = p*modulus s by simp [modulus,hp],Nat.squarefree_mul hc]
    exact ⟨hpr.squarefree,ih hrest⟩

private theorem primitive_product {N n : ℕ} (hn : n ≤ N) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) (hN : N.Coprime (modulus s)) (hn' : n.Coprime (modulus s)) :
    ((modulus s).totient:ℂ) * primitiveInner (modulus s) N n = ∏ p ∈ s, primitiveFactor N n p := by
  have hsq := squarefree_modulus s hs
  have hpr : (modulus s).primeFactors = s := Nat.primeFactors_prod hs
  rw [totient_modulus s hs,squarefreePrimitiveProjector hsq _ _
    (Nat.isCoprime_iff_coprime.mpr hN) (Nat.isCoprime_iff_coprime.mpr hn'),hpr,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hh : (1:ℝ) < p := by exact_mod_cast (hs p hp).one_lt
  have hne : (p:ℂ)-1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  simp only [primitiveFactor,primeResidue,character_branch hn]
  field_simp

private theorem modulus_coprime {N n : ℕ} (s : Finset ℕ) (hs : s ⊆ sievePrimes N)
    (hn : ∀ p ∈ sievePrimes N, ¬p ∣ n) :
    N.Coprime (modulus s) ∧ n.Coprime (modulus s) := by
  constructor <;> apply Nat.coprime_prod_right_iff.mpr <;> intro p hp
  · have h := small_prime (hs hp)
    exact (h.1.coprime_iff_not_dvd.mpr h.2.2).symm
  · exact ((small_prime (hs hp)).1.coprime_iff_not_dvd.mpr (hn p (hs hp))).symm

/-- All characters of one active squarefree modulus, separated by their
true primitive conductor, with the manuscript's normalizations. -/
theorem modulus_primitive_sum {N n : ℕ} (hn : n ≤ N) (s : Finset ℕ)
    (hs : s ⊆ sievePrimes N) (hfree : ∀ p ∈ sievePrimes N, ¬p ∣ n) :
    ((modulus s).totient:ℂ) * characterResidue N n (modulus s) =
      ∑ f ∈ s.powerset, ((modulus f).totient:ℂ) * primitiveInner (modulus f) N n := by
  have hprime (p) (hp : p ∈ s) := (small_prime (hs hp)).1
  have hd : 0 < modulus s := Finset.prod_pos (fun p hp => (hprime p hp).pos)
  have hc := modulus_coprime s hs hfree
  have hsum := Finset.sum_congr (s₁:=s.powerset) (s₂:=s.powerset) rfl (fun f hf =>
    primitive_product hn f (fun p hp => hprime p ((Finset.mem_powerset.mp hf) hp))
      (modulus_coprime f ((Finset.mem_powerset.mp hf).trans hs) hfree).1
      (modulus_coprime f ((Finset.mem_powerset.mp hf).trans hs) hfree).2)
  rw [hsum,←Finset.prod_one_add,character_residue_exact hd.ne' hc.1 hn]
  by_cases h : ∀ p ∈ s, p ∣ N-n
  · rw [ite_eq_left ((modulus_dvd_iff _ hprime _).mpr h),mul_one,totient_modulus s hprime]
    apply Finset.prod_congr rfl
    intro p hp
    simp [primitiveFactor,primeResidue,h p hp]
  · rw [ite_eq_right (fun h' => h ((modulus_dvd_iff _ hprime _).mp h')),mul_zero]
    push Not at h
    obtain ⟨p,hp,hnp⟩ := h
    exact (Finset.prod_eq_zero hp (by simp [primitiveFactor,primeResidue,hnp])).symm

theorem signedSieve_mul_right {N : ℕ} (f : Finset ℕ → ℂ) (c : ℂ) :
    signedSieve N (fun s => f s*c) = signedSieve N f*c := by
  unfold signedSieve
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [←Finset.sum_mul,←Finset.sum_mul]
  ring

theorem signedSieve_sum {ι : Type*} (N : ℕ) (S : Finset ι) (f : ι → Finset ℕ → ℂ) :
    signedSieve N (fun s => ∑ i ∈ S, f i s) = ∑ i ∈ S, signedSieve N (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [signedSieve]
  | @insert i S hi ih => simp only [Finset.sum_insert hi,signedSieve_add,ih]

def conductorCoefficient (N : ℕ) (f : Finset ℕ) : ℂ :=
  signedSieve N (fun s => if f ⊆ s then 1 / ((modulus s).totient:ℂ) else 0)

/-- Exact signed coefficient A_f of every primitive projector. The finite set
of possible indices adapts to the sieve primes dividing N. -/
theorem sieve_primitive_expansion (N n : ℕ) (hn : n ≤ N)
    (hfree : ∀ p ∈ sievePrimes N, ¬p ∣ n) :
    (sieveWeight N (N-n):ℂ) = ∑ f ∈ (sievePrimes N).powerset,
      conductorCoefficient N f * (((modulus f).totient:ℂ) * primitiveInner (modulus f) N n) := by
  let A := fun f => (((modulus f).totient:ℂ) * primitiveInner (modulus f) N n)
  rw [sieve_character_expansion N n hn]
  calc
    _ = signedSieve N (fun s => ∑ f ∈ (sievePrimes N).powerset,
       (if f ⊆ s then 1/((modulus s).totient:ℂ) else 0) * A f) := by
      apply signedSieve_congr
      intro s hs
      have hpos : 0 < modulus s := Finset.prod_pos (fun p hp => (small_prime (hs hp)).1.pos)
      have hφ : ((modulus s).totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hpos).ne'
      have hfilter : ((sievePrimes N).powerset.filter fun f => f ⊆ s) = s.powerset := by
        ext f
        simp only [Finset.mem_filter,Finset.mem_powerset,and_iff_right_iff_imp]
        exact fun h => h.trans hs
      simp only [ite_mul,zero_mul,←Finset.sum_filter,hfilter,←Finset.mul_sum]
      have h := modulus_primitive_sum hn s hs hfree
      change (modulus s).totient * _ = ∑ f ∈ s.powerset, A f at h
      rw [←h]
      field_simp
    _ = _ := by
      rw [signedSieve_sum]
      apply Finset.sum_congr rfl
      intro f hf
      exact signedSieve_mul_right _ _

end
end ChenSections.LowerSwitchedProofConductors
