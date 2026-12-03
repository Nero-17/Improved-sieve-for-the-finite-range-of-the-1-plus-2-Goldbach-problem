import ChenSections.UpperBranchLowConductor
import ChenSections.UpperErrorProof

namespace ChenSections.UpperBranchRawAP
open Real Finset UpperErrorLowCharacter UpperErrorProof UpperBranchLowConductor UpperProduct

/-- The same center is used in every reduced residue class and in the
ordinary prime-counting estimate. -/
def UniformAP (center : ℝ → ℝ) : Prop :=
  ∀ (x:ℝ) (r:ℕ), 409.4 ≤ log x → 0<x → 3≤r → (r:ℝ)^2≤x →
    ∀ b : (ZMod r)ˣ, |((residueSlice (primesAtMost x) (b:ZMod r)).card:ℝ)-
        center x/(r.totient:ℝ)| ≤ UpperErrors.qPlus (log x)*√x*log x

theorem switched_endpoint {center : ℝ → ℝ} (hAP : UniformAP center) {L x : ℝ} {r : ℕ}
    (hL : 4600 ≤ L) (hx : exp (0.089*L) ≤ x) (hr : 1<r) (hrx : (r:ℝ)^2≤x) :
    PrimeAPEndpoint x r := by
  have hx0 := (exp_pos _).trans_le hx
  have hl := log_le_log (exp_pos _) hx
  rw [log_exp] at hl
  have h409 : 409.4 ≤ log x := by linarith
  by_cases h2 : r=2
  · subst r
    refine ⟨((residueSlice (primesAtMost x) (1:ZMod 2)).card:ℝ),?_⟩
    intro b
    have he : b = 1 := by decide +revert
    rw [he]; simp only [Units.val_one,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (by linarith)
  · refine ⟨center x/(r.totient:ℝ),fun b => (hAP x r h409 hx0 (by omega) hrx b).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (UpperErrors.qPlus_switched_range _ h409).le (sqrt_nonneg _)) (by linarith)

theorem closed_primes {N : ℕ} (h : ¬N.Prime) : primesAtMost (N:ℝ)=fullPrimes N := by
  ext p
  simp only [primesAtMost,fullPrimes,mem_filter,mem_range,Nat.floor_natCast,Nat.lt_succ_iff]
  exact ⟨fun ⟨hp,hpr⟩ => ⟨lt_of_le_of_ne hp (fun hh => h (hh ▸ hpr)),hpr⟩,fun ⟨hp,hpr⟩ => ⟨hp.le,hpr⟩⟩

theorem ordinary_ap_coarse {center : ℝ → ℝ} (hAP : UniformAP center) {N d : ℕ}
    (hN : N≠0) (hNp : ¬N.Prime) (he : Even N) (hL : 4600 ≤ log N) (hd : 0<d)
    (hdsq : (d:ℝ)^2≤N) (hc : d.Coprime N)
    (hpi : |((primesAtMost (N:ℝ)).card:ℝ)-center N| ≤ 0.34*√N*log N+1) :
    |((progressionPrimes N d).card:ℝ)-((ordinaryPrimes N).card:ℝ)/(d.totient:ℝ)| ≤
         0.36*√N*log N := by
  have hN0 : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hL0 : 0<log (N:ℝ) := by linarith
  by_cases h1 : d=1
  · subst d; simp; positivity
  have h2 : d≠2 := by
    rintro rfl; exact (Nat.prime_two.coprime_iff_not_dvd.mp hc) (even_iff_two_dvd.mp he)
  have hphi : 2 ≤ d.totient := by
    have h := Nat.totient_pos.mpr hd
    have hn : d.totient≠1 := by intro hh; rcases Nat.totient_eq_one_iff.mp hh with h|h <;> contradiction
    omega
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime N d).mpr hc.symm
  have hraw := hAP (N:ℝ) d (by linarith) hN0 (by omega) hdsq u
  have heq : residueSlice (primesAtMost (N:ℝ)) (u:ZMod d)=fullProgressionPrimes N d := by
    ext p; rw [residueSlice,mem_filter,closed_primes hNp,progression_mem_iff]
    simp only [fullPrimes,mem_filter,mem_range,hu,ZMod.natCast_eq_natCast_iff]; tauto
  rw [heq] at hraw
  rw [closed_primes hNp] at hpi
  have h := progression_recenter hN hphi (center N) _ _ hraw hpi
  apply h.trans
  have hs : 1000 ≤ √(N:ℝ) := by
    have h' := UpperProduct.sqrt_above_log N hN0 (by linarith)
    linarith
  have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (UpperErrors.qPlus_upper_range (log N) hL).le (sqrt_nonneg (N:ℝ))) hL0.le
  have hF := UpperProduct.primeFactors_card_le N hN
  nlinarith only [hA,hF,mul_le_mul_of_nonneg_right hs hL0.le,hL]

theorem ordinary_ap {center : ℝ → ℝ} (hAP : UniformAP center) (N : ℕ) (hN : N≠0)
    (he : Even N) {L : ℝ} (hlog : log N=L) (hL : 4600 ≤ L)
    (hpi : |((primesAtMost (N:ℝ)).card:ℝ)-center N| ≤ √N*L/(8*Real.pi))
    (d : ℕ) (hd : d ∈ Finset.Icc 1 ⌊√N/(L^3*√L)⌋₊) (hc : d.Coprime N) :
    |((progressionPrimes N d).card:ℝ)-((ordinaryPrimes N).card:ℝ)/(d.totient:ℝ)| ≤ 0.195*√N*L := by
  have hL0 : 0<L := by linarith
  have hN0 : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hN2 : N≠2 := by rintro rfl; norm_num at hlog; linarith [log_two_lt_d9]
  have hNp : ¬N.Prime := by
    intro hpr
    have h := (Nat.dvd_prime hpr).mp (even_iff_two_dvd.mp he)
    omega
  have hdpos := (mem_Icc.mp hd).1
  by_cases h1 : d=1
  · subst d; simp; positivity
  have h2 : d≠2 := by
    rintro rfl
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hc) (even_iff_two_dvd.mp he)
  have hphi : 2 ≤ d.totient := by
    have h := Nat.totient_pos.mpr hdpos
    have hn : d.totient≠1 := by intro hh; rcases Nat.totient_eq_one_iff.mp hh with h|h <;> contradiction
    omega
  have hbound := (Nat.cast_le.mpr (mem_Icc.mp hd).2 : (d:ℝ) ≤ (⌊√N/(L^3*√L)⌋₊:ℝ)).trans
    (Nat.floor_le (by positivity))
  have hsqrt : 1 ≤ √L := (one_le_sqrt).mpr (by linarith)
  have hl3 : 1 ≤ L^3 := one_le_pow₀ (by linarith : 1≤L)
  have hd' := hbound.trans (div_le_self (sqrt_nonneg _) (one_le_mul_of_one_le_of_one_le hl3 hsqrt))
  have hdsq : (d:ℝ)^2 ≤ N := (pow_le_pow_left₀ (Nat.cast_nonneg _) hd' 2).trans_eq (sq_sqrt hN0.le)
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime N d).mpr hc.symm
  have hraw := hAP (N:ℝ) d (by linarith) hN0 (by omega) hdsq u
  have heq : residueSlice (primesAtMost (N:ℝ)) (u:ZMod d) = fullProgressionPrimes N d := by
    ext p
    rw [residueSlice,mem_filter,closed_primes hNp,progression_mem_iff]
    simp only [fullPrimes,mem_filter,mem_range,hu,ZMod.natCast_eq_natCast_iff]
    tauto
  rw [heq] at hraw
  rw [closed_primes hNp] at hpi
  simpa only [hlog] using ordinary_ap_from_prime_estimates hN hphi (hlog ▸ hL) (center N) hraw (hlog ▸ hpi)

end ChenSections.UpperBranchRawAP
