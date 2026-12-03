import ChenSections.UpperSupportProofModuli
import ChenSections.UpperMass

namespace ChenSections.UpperSupportProof

noncomputable section

/-- The tuple records exactly the selected primes, in the order read by
the Rosser sieve. The third argument is the previously selected prefix,
most recent prime first, as in `UpperMass.rosserMass`. -/
def retainedWords (passes : List ℕ → ℕ → Bool) : Bool → List ℕ → List ℕ → List (List ℕ)
  | _, [], _ => [[]]
  | upper, p :: ps, selected =>
      retainedWords passes upper ps selected ++
      if !upper || passes selected p then
        (retainedWords passes (!upper) ps (p::selected)).map (List.cons p) else []

/-- A first rejection records both its selected prefix and the
remaining untested tail, whose full Euler product multiplies it. -/
def firstRejectedWords (passes : List ℕ → ℕ → Bool) :
    Bool → List ℕ → List ℕ → List (List ℕ × List ℕ)
  | _, [], _ => []
  | upper, p :: ps, selected =>
      firstRejectedWords passes upper ps selected ++
      if !upper || passes selected p then
        (firstRejectedWords passes (!upper) ps (p::selected)).map (fun w => (p::w.1,w.2))
      else [([p],ps)]

def signedMass (g : ℕ → ℝ) (w : List ℕ) : ℝ := (w.map (fun p => -(g p))).prod

def firstRejectedMass (g : ℕ → ℝ) (w : List ℕ × List ℕ) : ℝ :=
  (w.1.map g).prod * UpperMass.sieveProduct g w.2

private theorem signedSum_cons (g : ℕ → ℝ) (p : ℕ) (ws : List (List ℕ)) :
    ((ws.map (List.cons p)).map (signedMass g)).sum =
      -(g p) * (ws.map (signedMass g)).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    change -(g p) * (w.map (fun n => -(g n))).prod + _ = _
    unfold signedMass
    ring

private theorem rejectedSum_cons (g : ℕ → ℝ) (p : ℕ) (ws : List (List ℕ × List ℕ)) :
    ((ws.map (fun w => (p::w.1,w.2))).map (firstRejectedMass g)).sum =
      g p * (ws.map (firstRejectedMass g)).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    unfold firstRejectedMass
    simp only [List.map_cons, List.prod_cons]
    ring

/-- The actual signed tuple expansion computes the recursive upper
and lower mass, for densities or for divisibility indicators. -/
theorem retainedWords_mass (g : ℕ → ℝ) (passes : List ℕ → ℕ → Bool)
    (upper : Bool) (ps selected : List ℕ) :
    ((retainedWords passes upper ps selected).map (signedMass g)).sum =
      if upper then (UpperMass.rosserMass g passes ps selected).1
      else (UpperMass.rosserMass g passes ps selected).2 := by
  induction ps generalizing upper selected with
  | nil => cases upper <;> simp [retainedWords, signedMass, UpperMass.rosserMass]
  | cons p ps ih =>
    cases upper <;> cases hp : passes selected p <;>
      simp [retainedWords, UpperMass.rosserMass, hp, List.map_append, List.sum_append,
        -List.map_map, signedSum_cons, ih, sub_eq_add_neg]

/-- Expansion of the recursive gap as a sum over actual first rejected
prefixes. This formula keeps the missing-prime/Euler product exact. -/
theorem firstRejectedWords_mass (g : ℕ → ℝ) (passes : List ℕ → ℕ → Bool)
    (upper : Bool) (ps selected : List ℕ) :
    ((firstRejectedWords passes upper ps selected).map (firstRejectedMass g)).sum =
      if upper then (UpperMass.rejectedMass g passes ps selected).1
      else (UpperMass.rejectedMass g passes ps selected).2 := by
  induction ps generalizing upper selected with
  | nil => cases upper <;> simp [firstRejectedWords, UpperMass.rejectedMass]
  | cons p ps ih =>
    cases upper <;> cases hp : passes selected p <;>
      simp [firstRejectedWords, UpperMass.rejectedMass, hp, List.map_append, List.sum_append,
        -List.map_map, rejectedSum_cons, ih, firstRejectedMass]

theorem retained_sublist (passes : List ℕ → ℕ → Bool) (upper : Bool) (ps selected w : List ℕ)
    (hw : w ∈ retainedWords passes upper ps selected) : w.Sublist ps := by
  induction ps generalizing upper selected w with
  | nil => simpa [retainedWords] using hw
  | cons p ps ih =>
    unfold retainedWords at hw
    rcases List.mem_append.mp hw with h | h
    · exact (ih _ _ _ h).cons p
    · split at h
      · obtain ⟨w',hw',rfl⟩ := List.mem_map.mp h
        exact (ih _ _ _ hw').cons_cons p
      · simp at h

theorem prime_dvd_list_product (r : ℕ) (hr : r.Prime) (w : List ℕ)
    (hp : ∀ p ∈ w, p.Prime) (hd : r ∣ w.prod) : r ∈ w := by
  induction w with
  | nil => simp [hr.ne_one] at hd
  | cons p w ih =>
    rcases hr.dvd_mul.mp hd with h | h
    · rcases (Nat.dvd_prime (hp p (by simp))).mp h with h1 | h2
      · exact (hr.ne_one h1).elim
      · simp [h2]
    · exact List.mem_cons_of_mem _ (ih (fun q hq => hp q (by simp [hq])) h)

/-- Distinct retained words produce distinct actual integer moduli. -/
theorem retained_moduli_nodup (passes : List ℕ → ℕ → Bool) (upper : Bool)
    (ps selected : List ℕ) (hps : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime) :
    ((retainedWords passes upper ps selected).map List.prod).Nodup := by
  induction ps generalizing upper selected with
  | nil => simp [retainedWords]
  | cons p ps ih =>
    obtain ⟨hpnot,hnodup⟩ := List.nodup_cons.mp hps
    have htail : ∀ q ∈ ps, q.Prime := fun q hq => hp q (by simp [hq])
    have hpp := hp p (by simp)
    have hskip := ih upper selected hnodup htail
    have htake := ih (!upper) (p::selected) hnodup htail
    unfold retainedWords
    split
    · rw [List.map_append, List.nodup_append]
      have he (ws : List (List ℕ)) : ((ws.map (List.cons p)).map List.prod) =
          (ws.map List.prod).map (fun t => p*t) := by simp [List.map_map,Function.comp_def]
      rw [he]
      refine ⟨hskip,htake.map (fun a b hh => Nat.eq_of_mul_eq_mul_left hpp.pos hh),?_⟩
      intro m hm n hn heq
      subst n
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
      obtain ⟨d,_,hd⟩ := List.mem_map.mp hn
      have hsub := retained_sublist passes upper ps selected w hw
      have hdiv : p ∣ w.prod := ⟨d,hd.symm⟩
      exact hpnot (hsub.subset (prime_dvd_list_product p hpp w
        (fun q hq => htail q (hsub.subset hq)) hdiv))
    · simpa using hskip

def retainedCoefficient (passes : List ℕ → ℕ → Bool) (upper : Bool) (ps : List ℕ)
    (modulus : ℕ) : ℝ :=
  match (retainedWords passes upper ps []).find? (fun w => w.prod == modulus) with
  | none => 0
  | some w => (-1:ℝ)^w.length

theorem retainedCoefficient_abs_le (passes : List ℕ → ℕ → Bool) (upper : Bool) (ps : List ℕ)
    (d : ℕ) : |retainedCoefficient passes upper ps d| ≤ 1 := by
  unfold retainedCoefficient
  split <;> simp [abs_pow]

def labelPasses (label : ℕ → ℝ) (level : ℝ) (selected : List ℕ) (p : ℕ) : Bool :=
  decide ((selected.map label).sum + 3*label p < level)

private theorem retained_prefix_tests (label : ℕ → ℝ) (level : ℝ)
    (initial current : Bool) (ps selected w : List ℕ)
    (hstate : UpperSupport.passesPrefixTests initial level (selected.map label))
    (hnext : current = true ↔ (selected.length+1) % 2 = (if initial then 1 else 0))
    (hw : w ∈ retainedWords (labelPasses label level) current ps selected) :
    UpperSupport.passesPrefixTests initial level ((w.reverse ++ selected).map label) := by
  induction ps generalizing current selected w with
  | nil =>
    have hnil : w = [] := by simpa [retainedWords] using hw
    simpa [hnil] using hstate
  | cons p ps ih =>
    unfold retainedWords at hw
    rcases List.mem_append.mp hw with h | h
    · exact ih current selected w hstate hnext h
    · split at h
      next hallow =>
        obtain ⟨w',hw',rfl⟩ := List.mem_map.mp h
        have hstate' : UpperSupport.passesPrefixTests initial level
            ((p::selected).map label) := by
          refine ⟨hstate,?_⟩
          intro hparity
          have hcurr := hnext.mpr (by simpa only [List.length_map] using hparity)
          have htest : (selected.map label).sum + 3*label p < level := by
            simpa [hcurr,labelPasses] using hallow
          simp only [List.sum_cons]
          linarith
        have hnext' : (!current) = true ↔
            ((p::selected).length+1)%2 = (if initial then 1 else 0) := by
          cases initial <;> cases current <;> simp at hnext ⊢ <;> omega
        simpa [List.append_assoc] using ih (!current) (p::selected) w' hstate' hnext' hw'
      next => simp at h

theorem retained_label_sum (label : ℕ → ℝ) (level : ℝ) (upper : Bool) (ps w : List ℕ)
    (hlevel : 0 ≤ level) (hlabels : ∀ p ∈ ps, 0 ≤ label p ∧ label p ≤ level)
    (horder : (ps.map label).Pairwise (· ≥ ·))
    (hw : w ∈ retainedWords (labelPasses label level) upper ps []) :
    (w.map label).sum ≤ level := by
  have hp := retained_prefix_tests label level upper upper ps [] w (by trivial)
    (by cases upper <;> decide) hw
  simp only [List.append_nil] at hp
  have hs := retained_sublist _ upper ps [] w hw
  have ho := horder.sublist (hs.map label)
  have hle := UpperSupport.retained_prefix_sum upper level (w.reverse.map label) hlevel
    (by
      intro t ht
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      exact hlabels p (hs.subset (by simpa using hp)))
    (by simpa [List.map_reverse,List.pairwise_reverse] using ho) hp
  simpa [List.map_reverse] using hle

theorem signedMass_eq (g : ℕ → ℝ) (w : List ℕ) :
    signedMass g w = (-1:ℝ)^w.length * (w.map g).prod := by
  induction w with
  | nil => simp [signedMass]
  | cons p w ih =>
    change -(g p)*signedMass g w = _
    rw [ih]
    simp only [List.length_cons,List.map_cons,List.prod_cons,pow_succ]
    ring

private theorem find_word (ws : List (List ℕ)) (h : (ws.map List.prod).Nodup)
    (w : List ℕ) (hw : w ∈ ws) :
    ws.find? (fun v => v.prod == w.prod) = some w := by
  induction ws with
  | nil => simp at hw
  | cons a ws ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hw with he | he
    · subst a
      simp
    · have hm : w.prod ∈ ws.map List.prod := List.mem_map.mpr ⟨w,he,rfl⟩
      have hne : a.prod ≠ w.prod := fun heq => hn (heq ▸ hm)
      simpa [hne] using ih ht he

theorem retainedCoefficient_of_word (passes : List ℕ → ℕ → Bool) (upper : Bool)
    (ps w : List ℕ) (hps : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime)
    (hw : w ∈ retainedWords passes upper ps []) :
    retainedCoefficient passes upper ps w.prod = (-1:ℝ)^w.length := by
  unfold retainedCoefficient
  rw [find_word _ (retained_moduli_nodup passes upper ps [] hps hp) w hw]

/-- The integer coefficient, read from the actual modulus, reconstructs
the sieve mass. This also applies when the multiplicative densities
are the zero-one divisibility indicators. -/
theorem mass_from_actual_coefficients (g : ℕ → ℝ) (passes : List ℕ → ℕ → Bool)
    (upper : Bool) (ps : List ℕ) (hps : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime) :
    ((retainedWords passes upper ps []).map (fun w =>
      retainedCoefficient passes upper ps w.prod * (w.map g).prod)).sum =
      if upper then (UpperMass.rosserMass g passes ps []).1
      else (UpperMass.rosserMass g passes ps []).2 := by
  rw [← retainedWords_mass g passes upper ps []]
  congr 1
  apply List.map_congr_left
  intro w hw
  rw [retainedCoefficient_of_word passes upper ps w hps hp hw,signedMass_eq]

private theorem labels_sorted (x : ℝ) (label : ℕ → ℝ) (ps : List ℕ)
    (hpr : ∀ p ∈ ps, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hlabel : ∀ p ∈ ps, primeLabelLeft x p ≤ label p ∧ label p ≤ primeLabelRight x p)
    (hsort : ps.Pairwise (· > ·)) : (ps.map label).Pairwise (· ≥ ·) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hord,htail⟩ := List.pairwise_cons.mp hsort
    apply List.pairwise_cons.mpr
    constructor
    · intro t ht
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      have hq' := hpr q (List.mem_cons_of_mem _ hq)
      have hp' := hpr p (by simp)
      have h2 : (2:ℝ) < q := by exact_mod_cast (show 2<q by omega)
      exact ((hlabel q (List.mem_cons_of_mem _ hq)).2.trans
        (ordered_prime_labels x q p hq'.1 h2 (hord q hq) hp'.2.2)).trans
        (hlabel p (by simp)).1
    · exact ih (fun q hq => hpr q (List.mem_cons_of_mem _ hq))
        (fun q hq => hlabel q (List.mem_cons_of_mem _ hq)) htail

/-- Full modulus support of each term actually returned by the
recursive Rosser sieve for an arbitrary realization of its labels. -/
theorem rosser_word_modulus (hprod : TailPrimeProductEstimate)
    (x level : ℝ) (ps w : List ℕ) (small : Finset ℕ) (upper : Bool) (label : ℕ → ℝ)
    (hx : 409.4 ≤ Real.log x) (hlevel : Real.log x ≤ level)
    (hsmall : small ⊆ smallPrimes) (hpr : ∀ p ∈ ps, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hsort : ps.Pairwise (· > ·))
    (hlabel : ∀ p ∈ ps, primeLabelLeft x p ≤ label p ∧ label p ≤ primeLabelRight x p)
    (hw : w ∈ retainedWords (labelPasses label level) upper ps []) :
    Real.log (((∏ p ∈ small, p) * w.prod : ℕ) : ℝ) ≤ (level+25)/0.9879+15.4 := by
  have hsub := retained_sublist _ upper ps [] w hw
  have hnd : w.Nodup := (hsort.imp (fun hab => ne_of_gt hab)).sublist hsub
  have hsum := retained_label_sum label level upper ps w (by linarith)
    (by
      intro p hp
      have hm := hpr p hp
      have h2 : (2:ℝ) < p := by exact_mod_cast (show 2<p by omega)
      have hleft : 0 ≤ primeLabelLeft x p :=
        div_nonneg (by linarith) (reciprocalPrimeProduct_pos p x h2).le
      exact ⟨hleft.trans (hlabel p hp).1,
        ((hlabel p hp).2.trans (primeLabelRight_le_log x p hm.1 h2 hm.2.2)).trans hlevel⟩)
    (labels_sorted x label ps hpr hlabel hsort) hw
  have hb := retained_real_modulus hprod x level small w.toFinset label hx hsmall
    (fun p hp => hpr p (hsub.subset (List.mem_toFinset.mp hp)))
    (fun p hp => (hlabel p (hsub.subset (List.mem_toFinset.mp hp))).1)
    (by simpa only [List.sum_toFinset _ hnd] using hsum)
  simpa [realModulus,List.prod_toFinset _ hnd] using hb

open MeasureTheory

def averagedCoefficient {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (labels : Ω → ℕ → ℝ) (level : ℝ) (upper : Bool) (ps : List ℕ) (d : ℕ) : ℝ :=
  ∫ σ, retainedCoefficient (labelPasses (labels σ) level) upper ps d ∂μ

theorem averagedCoefficient_abs_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (labels : Ω → ℕ → ℝ) (level : ℝ) (upper : Bool)
    (ps : List ℕ) (d : ℕ) : |averagedCoefficient μ labels level upper ps d| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ:=μ) (C:=1)
    (f:=fun σ => retainedCoefficient (labelPasses (labels σ) level) upper ps d)
    (Filter.Eventually.of_forall (fun σ : Ω => by
      simpa [Real.norm_eq_abs] using retainedCoefficient_abs_le
        (labelPasses (labels σ) level) upper ps d))
  simpa [averagedCoefficient, Real.norm_eq_abs] using h

private theorem find_none (ws : List (List ℕ)) (d : ℕ)
    (hn : ∀ w ∈ ws, w.prod ≠ d) : ws.find? (fun w => w.prod == d) = none := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have he := hn w (by simp)
    simpa [he] using ih (fun a ha => hn a (List.mem_cons_of_mem _ ha))

theorem coefficient_outside_support (hprod : TailPrimeProductEstimate)
    (x level : ℝ) (ps : List ℕ) (small : Finset ℕ) (upper : Bool) (label : ℕ → ℝ)
    (hx : 409.4 ≤ Real.log x) (hlevel : Real.log x ≤ level)
    (hsmall : small ⊆ smallPrimes) (hpr : ∀ p ∈ ps, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hsort : ps.Pairwise (· > ·))
    (hlabel : ∀ p ∈ ps, primeLabelLeft x p ≤ label p ∧ label p ≤ primeLabelRight x p)
    (d : ℕ) (hlarge : (level+25)/0.9879+15.4 < Real.log (((∏ p ∈ small,p)*d : ℕ) : ℝ)) :
    retainedCoefficient (labelPasses label level) upper ps d = 0 := by
  unfold retainedCoefficient
  rw [find_none _ d]
  intro w hw he
  exact (not_lt_of_ge (rosser_word_modulus hprod x level ps w small upper label hx hlevel
    hsmall hpr hsort hlabel hw)) (he ▸ hlarge)

theorem averagedCoefficient_outside_support {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (hprod : TailPrimeProductEstimate) (x level : ℝ)
    (ps : List ℕ) (small : Finset ℕ) (upper : Bool) (labels : Ω → ℕ → ℝ)
    (hx : 409.4 ≤ Real.log x) (hlevel : Real.log x ≤ level)
    (hsmall : small ⊆ smallPrimes) (hpr : ∀ p ∈ ps, p.Prime ∧ 23 ≤ p ∧ (p:ℝ) < x)
    (hsort : ps.Pairwise (· > ·))
    (hlabels : ∀ᵐ σ ∂μ, ∀ p ∈ ps, primeLabelLeft x p ≤ labels σ p ∧ labels σ p ≤ primeLabelRight x p)
    (d : ℕ) (hlarge : (level+25)/0.9879+15.4 < Real.log (((∏ p ∈ small,p)*d : ℕ) : ℝ)) :
    averagedCoefficient μ labels level upper ps d = 0 := by
  unfold averagedCoefficient
  calc
    _ = ∫ _ : Ω, (0:ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hlabels] with σ hσ
      exact coefficient_outside_support hprod x level ps small upper (labels σ) hx hlevel
        hsmall hpr hsort hσ d hlarge
    _ = _ := by simp

end
end ChenSections.UpperSupportProof
