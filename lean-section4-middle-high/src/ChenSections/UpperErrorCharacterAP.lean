import ChenSections.UpperErrorProjection
import ChenSections.UpperErrorProof

namespace ChenSections.UpperErrorCharacterAP

open Finset UpperErrorProof UpperErrorProjection UpperProduct Real
open scoped Classical

private theorem singleton_pairs (N d : ℕ) :
    congruentPairs (fullPrimes N) {1} N d = fullProgressionPrimes N d ×ˢ {1} := by
  ext ⟨p,n⟩
  simp only [congruentPairs,mem_filter,mem_product,mem_singleton,progression_mem_iff,fullPrimes,mem_range]
  constructor
  · rintro ⟨⟨⟨hp,hpr⟩,rfl⟩,hm⟩
    exact ⟨⟨hpr,hp,by simpa using hm⟩,rfl⟩
  · rintro ⟨⟨hpr,hp,hm⟩,rfl⟩
    exact ⟨⟨⟨hp,hpr⟩,rfl⟩,by simpa using hm⟩

/-- Direct ordinary AP error from nonprincipal prime character sums. The
principal character contributes exactly the count of units among the primes. -/
theorem full_AP_character_bound (N d : ℕ) [NeZero d] (hc : N.Coprime d) {E : ℝ} (hE : 0 ≤ E)
    (hχ : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ‖characterColumn (fullPrimes N) χ‖ ≤ E) :
    |((fullProgressionPrimes N d).card:ℝ) - ((fullPrimes N).filter (fun p => p.Coprime d)).card /
      (d.totient:ℝ)| ≤ E := by
  have h := rectangle_nonprincipal (fullPrimes N) {1} N d hc
  rw [singleton_pairs,card_product] at h
  have hone (χ : DirichletCharacter ℂ d) : characterColumn {1} χ = 1 := by simp [characterColumn]
  have hfilter : ({1}:Finset ℕ).filter (fun n => n.Coprime d) = {1} := by simp
  simp only [hfilter,card_singleton,mul_one,hone,norm_one,Nat.cast_one] at h
  apply h.trans
  have htot : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  rw [one_div,mul_comm _ (∑ _χ ∈ _, _),← div_eq_mul_inv,div_le_iff₀ htot]
  calc
    _ ≤ ∑ _χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1, E :=
      sum_le_sum (fun χ hmem => hχ χ (mem_erase.mp hmem).1)
    _ ≤ E*d.totient := by
      rw [sum_const,nsmul_eq_mul,mul_comm E]
      apply mul_le_mul_of_nonneg_right _ hE
      exact_mod_cast (card_le_card (erase_subset 1 (univ : Finset (DirichletCharacter ℂ d)))).trans_eq
        (by rw [card_univ,← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d])

theorem ordinary_AP_of_nonprincipal (N d : ℕ) [NeZero d] (hc : N.Coprime d)
    (hd : 2 ≤ d.totient) (hdN : d ≤ N) (hL : 4600 ≤ log N)
    (hχ : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
        ‖characterColumn (fullPrimes N) χ‖ ≤ 0.18*sqrt N*log N) :
    |((progressionPrimes N d).card:ℝ) - (ordinaryPrimes N).card/(d.totient:ℝ)| ≤
      0.195*sqrt N*log N := by
  have hn : N ≠ 0 := by rintro rfl; norm_num at hL
  have hN : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog : 0 ≤ log N := by linarith
  have hfull := full_AP_character_bound N d hc (by positivity) hχ
  have hrem := deleted_prime_bound (fullPrimes N) (NeZero.ne d) (fun p hp => (mem_filter.mp hp).2)
  have hnn : ((fullPrimes N).filter (fun p => p.Coprime d)).card ≤ (fullPrimes N).card :=
    card_le_card (filter_subset _ _)
  rw [← abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hnn))] at hrem
  have hr := progression_recenter hn hd _ _ _ hfull hrem
  have hlogd : log d ≤ log N := log_le_log (by exact_mod_cast NeZero.pos d) (by exact_mod_cast hdN)
  have hd' : (d.primeFactors.card:ℝ) ≤ 2*log N := (primeFactors_card_le d (NeZero.ne d)).trans (mul_le_mul_of_nonneg_left
    hlogd (by norm_num : (0:ℝ)≤2))
  have hs := sqrt_above_log (N:ℝ) hN (by linarith)
  have hb := mul_le_mul_of_nonneg_right (show 1000 ≤ sqrt N by linarith) hlog
  apply hr.trans
  linarith only [hb,hd',primeFactors_card_le N hn,hlog]

theorem ordinary_AP_of_closed_nonprincipal (N d : ℕ) [NeZero d] (hc : N.Coprime d)
    (hd : 2 ≤ d.totient) (hdN : d ≤ N) (hL : 4600 ≤ log N)
    (hχ : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
        ‖characterColumn (primesAtMost N) χ‖ ≤ 4.2*sqrt N*log N) :
    |((progressionPrimes N d).card:ℝ) - (ordinaryPrimes N).card/(d.totient:ℝ)| ≤
      4.4*sqrt N*log N := by
  have hn : N ≠ 0 := by rintro rfl; norm_num at hL
  have hN : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog : 0 ≤ log N := by linarith
  have hp (χ : DirichletCharacter ℂ d) (hχ' : χ ≠ 1) :
      ‖characterColumn (fullPrimes N) χ‖ ≤ 4.2*sqrt N*log N+1 := by
    by_cases hprime : N.Prime
    · have hset : primesAtMost (N:ℝ) = insert N (fullPrimes N) := by
        simp [primesAtMost,fullPrimes,Finset.range_add_one,Finset.filter_insert,hprime]
      have hnot : N ∉ fullPrimes N := by simp [fullPrimes]
      have heq : characterColumn (primesAtMost N) χ = χ (N:ZMod d) + characterColumn (fullPrimes N) χ := by
        simp only [hset,characterColumn,Finset.sum_insert hnot]
      have he : characterColumn (fullPrimes N) χ = characterColumn (primesAtMost N) χ - χ (N:ZMod d) := by
        rw [heq]; abel
      rw [he]
      exact (norm_sub_le _ _).trans (add_le_add (hχ χ hχ') (χ.norm_le_one _))
    · have hset : primesAtMost (N:ℝ) = fullPrimes N := by
        simp [primesAtMost,fullPrimes,Finset.range_add_one,Finset.filter_insert,hprime]
      rw [← hset]
      linarith only [hχ χ hχ']
  have hf := full_AP_character_bound N d hc (by positivity) hp
  have hrem := deleted_prime_bound (fullPrimes N) (NeZero.ne d) (fun p h => (mem_filter.mp h).2)
  have hnn : ((fullPrimes N).filter (fun p => p.Coprime d)).card ≤ (fullPrimes N).card :=
    card_le_card (filter_subset _ _)
  rw [← abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hnn))] at hrem
  have hr := progression_recenter hn hd _ _ _ hf hrem
  have hlogd : log d ≤ log N := log_le_log (by exact_mod_cast NeZero.pos d) (by exact_mod_cast hdN)
  have hs := sqrt_above_log (N:ℝ) hN (by linarith)
  have hb := mul_le_mul_of_nonneg_right (show 1000 ≤ sqrt N by linarith) hlog
  apply hr.trans
  linarith only [hb,primeFactors_card_le d (NeZero.ne d),primeFactors_card_le N hn,hlogd,hL]

end ChenSections.UpperErrorCharacterAP
