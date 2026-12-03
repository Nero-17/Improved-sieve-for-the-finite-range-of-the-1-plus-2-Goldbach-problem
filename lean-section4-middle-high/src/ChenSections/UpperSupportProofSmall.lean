import ChenSections.UpperSupportProofWeights

namespace ChenSections.UpperSupportProof

noncomputable section

/-- Primes below 23 are expanded with both inclusion-exclusion terms. -/
def fullPasses (passes : List ℕ → ℕ → Bool) (v : List ℕ) (p : ℕ) : Bool :=
  if p < 23 then true else passes v p

theorem retainedWords_full_large (passes : List ℕ → ℕ → Bool)
    (ps : List ℕ) (hp : ∀ p ∈ ps, 23 ≤ p) (upper : Bool) (selected : List ℕ) :
    retainedWords (fullPasses passes) upper ps selected = retainedWords passes upper ps selected := by
  induction ps generalizing upper selected with
  | nil => rfl
  | cons p ps ih =>
    have hn := not_lt.mpr (hp p (by simp))
    have hpt := fun q hq => hp q (List.mem_cons_of_mem p hq)
    simp only [retainedWords,fullPasses,ite_eq_right hn,ih hpt]

theorem retainedWords_split (passes : List ℕ → ℕ → Bool) (ps ss : List ℕ)
    (upper : Bool) (selected w : List ℕ)
    (hw : w ∈ retainedWords passes upper (ps++ss) selected) :
    ∃ b a, w = b++a ∧ b ∈ retainedWords passes upper ps selected ∧ a.Sublist ss := by
  induction ps generalizing upper selected w with
  | nil => exact ⟨[],w,rfl,by simp [retainedWords],retained_sublist passes upper ss selected w hw⟩
  | cons p ps ih =>
    simp only [List.cons_append,retainedWords] at hw ⊢
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨b,a,he,hb,ha⟩ := ih upper selected w h
      exact ⟨b,a,he,List.mem_append_left _ hb,ha⟩
    · split at h
      next htest =>
        obtain ⟨w',hw',rfl⟩ := List.mem_map.mp h
        obtain ⟨b,a,he,hb,ha⟩ := ih (!upper) (p::selected) w' hw'
        exact ⟨p::b,a,by simp [he],List.mem_append_right _
          (by simp only [ite_eq_left htest]; exact List.mem_map.mpr ⟨b,hb,rfl⟩),ha⟩
      next => simp at h

theorem full_word_support (hprod : TailPrimeProductEstimate) (x level : ℝ)
    (ps ss w : List ℕ) (upper : Bool) (label : ℕ → ℝ)
    (hx : 409.4 ≤ Real.log x) (hlevel : Real.log x ≤ level)
    (hs : ∀ p ∈ ss, p ∈ smallPrimes) (hss : ss.Nodup)
    (hp : ∀ p ∈ ps, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hsort : ps.Pairwise (· > ·))
    (hlabel : ∀ p ∈ ps, primeLabelLeft x p ≤ label p ∧ label p ≤ primeLabelRight x p)
    (hw : w ∈ retainedWords (fullPasses (labelPasses label level)) upper (ps++ss) []) :
    Real.log (w.prod : ℝ) ≤ (level+25)/0.9879+15.4 := by
  obtain ⟨b,a,rfl,hb,ha⟩ := retainedWords_split _ ps ss upper [] w hw
  rw [retainedWords_full_large _ _ (fun p h => (hp p h).2.1)] at hb
  have hnd := hss.sublist ha
  have h := rosser_word_modulus hprod x level ps b a.toFinset upper label hx hlevel
    (fun p h => hs p (ha.subset (List.mem_toFinset.mp h))) hp hsort hlabel hb
  simpa [List.prod_toFinset _ hnd,mul_comm] using h

private theorem exact_small_mass (g : ℕ → ℝ) (passes : List ℕ → ℕ → Bool)
    (ss v : List ℕ) (hs : ∀ p ∈ ss, p < 23) :
    UpperMass.rosserMass g (fullPasses passes) ss v =
      (UpperMass.sieveProduct g ss,UpperMass.sieveProduct g ss) := by
  induction ss generalizing v with
  | nil => rfl
  | cons p ss ih =>
    have h := hs p (by simp)
    have ht := fun q hq => hs q (List.mem_cons_of_mem p hq)
    simp only [UpperMass.rosserMass,UpperMass.sieveProduct,fullPasses,ite_eq_left h,ih _ ht,ite_true]
    congr 1 <;> ring

/-- The genuine upper and lower masses factor out the full local
Euler product for the small primes expanded exactly. -/
theorem full_rosser_mass (g : ℕ → ℝ) (passes : List ℕ → ℕ → Bool)
    (ps ss v : List ℕ) (hp : ∀ p ∈ ps, 23 ≤ p) (hs : ∀ p ∈ ss, p < 23) :
    UpperMass.rosserMass g (fullPasses passes) (ps++ss) v =
      ((UpperMass.rosserMass g passes ps v).1 * UpperMass.sieveProduct g ss,
       (UpperMass.rosserMass g passes ps v).2 * UpperMass.sieveProduct g ss) := by
  induction ps generalizing v with
  | nil => simp [UpperMass.rosserMass,exact_small_mass g passes ss v hs]
  | cons p ps ih =>
    have h := not_lt.mpr (hp p (by simp))
    have ht := fun q hq => hp q (List.mem_cons_of_mem p hq)
    cases htest : passes v p <;>
      simp only [List.cons_append,UpperMass.rosserMass,fullPasses,ite_eq_right h,htest,Bool.false_eq_true,
        ite_false,ite_true,ih _ ht] <;> congr 1 <;> ring

end
end ChenSections.UpperSupportProof
