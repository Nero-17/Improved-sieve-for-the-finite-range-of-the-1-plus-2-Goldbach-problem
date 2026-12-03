import ChenSections.UpperSupportProofCanonical

namespace ChenSections.UpperSupportProof

open MeasureTheory UpperMassProof
noncomputable section

theorem canRow_arithmetic (N : ℕ) (x s : ℝ) (upper : Bool) (d : ℕ)
    (hd : d ∈ (canRow N x s upper).divisors) :
    0 < d ∧ d.Coprime N ∧ ∀ p, p.Prime → p ∣ d → (p:ℝ) < x := by
  have hposs := (Finset.mem_filter.mp hd).1
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hposs)
  have hsub := List.mem_sublists.mp hw
  have hall (p : ℕ) (hp : p ∈ w) := mem_eligible.mp (allList_mem.mp (hsub.subset hp))
  have hpr := fun p h => (hall p h).1.1
  have hprod (v : List ℕ) (hv : ∀ p ∈ v, p.Prime ∧ ¬p ∣ N) : 0 < v.prod ∧ v.prod.Coprime N := by
    induction v with
    | nil => simp
    | cons p v ih =>
      obtain ⟨hprime,hnd⟩ := hv p (by simp)
      obtain ⟨hpos,hcop⟩ := ih (fun q hq => hv q (List.mem_cons_of_mem _ hq))
      exact ⟨Nat.mul_pos hprime.pos hpos,(hprime.coprime_iff_not_dvd.mpr hnd).mul_left hcop⟩
  have h := hprod w (fun p hp => ⟨hpr p hp,(hall p hp).2⟩)
  exact ⟨h.1,h.2,fun p hp hd => (hall p (prime_dvd_list_product p hp w hpr hd)).1.2⟩

theorem canRow_squarefree (N : ℕ) (x s : ℝ) (upper : Bool) (d : ℕ)
    (hd : d ∈ (canRow N x s upper).divisors) : Squarefree d := by
  have hposs := (Finset.mem_filter.mp hd).1
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hposs)
  have hsub := List.mem_sublists.mp hw
  have hnd := (allList_nodup N x).sublist hsub
  have hprime (p : ℕ) (hp : p ∈ w) := (mem_eligible.mp (allList_mem.mp (hsub.subset hp))).1.1
  clear hw hsub hposs hd
  induction w with
  | nil => simp
  | cons p w ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hnd
    have hp := hprime p (by simp)
    have hrest := fun q hq => hprime q (List.mem_cons_of_mem _ hq)
    have hcop := hp.coprime_iff_not_dvd.mpr
      (fun h => hn (prime_dvd_list_product p hp w hrest h))
    exact (Nat.squarefree_mul hcop).2 ⟨hp.squarefree,ih ht hrest⟩

theorem canRow_support (hprod : TailPrimeProductEstimate) (N : ℕ) (x s : ℝ) (upper : Bool)
    (he : Even N) (hx : 409.4 ≤ Real.log x) (hx1 : 1 < x) (hs : 1 ≤ s)
    (d : ℕ) (hd : d ∈ (canRow N x s upper).divisors) :
    Real.log d ≤ (s*Real.log x+25)/0.9879+15.4 := by
  classical
  by_contra! hlarge
  apply (Finset.mem_filter.mp hd).2
  unfold meanCoefficient
  calc
    _ = ∫ _ : Fin (sortedPrimes x).length → ℝ, (0:ℝ)
          ∂allLabelLaw (sortedPrimes x).length (indexedDensity x) := by
      apply integral_congr_ae
      filter_upwards [sampleLabel_window_ae x hx1] with σ hwin
      unfold retainedCoefficient
      split
      next => rfl
      next w hfind =>
        have hw := List.mem_of_find?_eq_some hfind
        have hwd : w.prod = d := by simpa using List.find?_some hfind
        rw [← labelPasses_scale (sampleLabel x σ) s (Real.log x) (Real.log_pos hx1)] at hw
        have hb := full_word_support hprod x (s*Real.log x) (largePrimesList N x)
          (exactSmallPrimesList N x) w upper (fun p => sampleLabel x σ p * Real.log x) hx
          (by nlinarith [mul_nonneg (sub_nonneg.mpr hs) (Real.log_pos hx1).le])
          (fun _ hh => smallList_smallPrimes he hh) (Finset.sort_nodup _ _)
          (fun p hh => ⟨(mem_primeInterval.mp (largeList_primeInterval hh)).1,(mem_largeList.mp hh).2,
            (mem_primeInterval.mp (largeList_primeInterval hh)).2.2⟩)
          (largeList_sort N x) (fun p hh => ⟨(hwin p (largeList_primeInterval hh)).1.le,
            (hwin p (largeList_primeInterval hh)).2⟩) hw
        rw [hwd] at hb
        exact (not_lt_of_ge hb hlarge).elim
    _ = 0 := by simp

end
end ChenSections.UpperSupportProof
