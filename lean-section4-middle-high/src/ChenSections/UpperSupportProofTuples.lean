import ChenSections.UpperSupportProofEvents

namespace ChenSections.UpperSupportProof

noncomputable section

def primeIndex (x : ℝ) (p : ℕ) (hp : p ∈ primeInterval 23 x) : Fin (sortedPrimes x).length :=
  ⟨(primeAt_all x p hp).choose,(primeAt_all x p hp).choose_spec.1⟩

@[simp] theorem primeAt_index (x : ℝ) (p : ℕ) (hp : p ∈ primeInterval 23 x) :
    primeAt x (primeIndex x p hp) = p := (primeAt_all x p hp).choose_spec.2

def sampleLabel (x : ℝ) (sample : Fin (sortedPrimes x).length → ℝ) (p : ℕ) : ℝ :=
  if h : p ∈ primeInterval 23 x then sample (primeIndex x p h) else 0

def wordTuple (x : ℝ) (m : ℕ) (w : List ℕ) (hlen : w.length = m)
    (hp : ∀ p ∈ w, p ∈ primeInterval 23 x) : Fin m → Fin (sortedPrimes x).length :=
  fun k => primeIndex x (w[k.val]'(hlen ▸ k.isLt)) (hp _ (List.getElem_mem _))

theorem wordTuple_decodes (x : ℝ) (m : ℕ) (w : List ℕ) (hlen : w.length = m)
    (hp : ∀ p ∈ w, p ∈ primeInterval 23 x) :
    List.ofFn (fun k => primeAt x (wordTuple x m w hlen hp k)) = w := by
  apply List.ext_getElem
  · simp [hlen]
  · intro k h1 h2
    simp only [List.getElem_ofFn,wordTuple,primeAt_index]

theorem wordTuple_strict (x : ℝ) (m : ℕ) (w : List ℕ) (hlen : w.length = m)
    (hp : ∀ p ∈ w, p ∈ primeInterval 23 x) (hs : w.Pairwise (· > ·)) :
    StrictMono (wordTuple x m w hlen hp) := by
  intro i j hij
  have hgt : w[j.val]'(hlen ▸ j.isLt) < w[i.val]'(hlen ▸ i.isLt) :=
    List.pairwise_iff_getElem.mp hs _ _ _ _ hij
  by_contra! h
  rcases lt_or_eq_of_le h with hlt | he
  · have hh := primeAt_descends x _ _ (wordTuple x m w hlen hp i).isLt hlt
    simp only [wordTuple,primeAt_index] at hh
    omega
  · have hh := congrArg (fun u : Fin (sortedPrimes x).length => primeAt x u.val) he
    simp only [wordTuple,primeAt_index] at hh
    omega

theorem firstRejected_sublist (passes : List ℕ → ℕ → Bool) (upper : Bool)
    (ps w t : List ℕ) (hw : (w,t) ∈ firstRejectedWords passes upper ps []) : w.Sublist ps := by
  obtain ⟨front,earlier,p,rfl,rfl,hs⟩ := firstRejected_prefix passes upper ps [] w t hw
  exact hs.append ((List.nil_sublist t).cons_cons p)

theorem sample_projects (x : ℝ) (sample : Fin (sortedPrimes x).length → ℝ) (m : ℕ)
    (w : List ℕ) (hlen : w.length = m) (hp : ∀ p ∈ w, p ∈ primeInterval 23 x) (k : Fin m) :
    sampleLabel x sample (primeAt x (wordTuple x m w hlen hp k)) =
      sample (wordTuple x m w hlen hp k) := by
  simp only [wordTuple,primeAt_index,sampleLabel,dite_eq_left (hp _ (List.getElem_mem _))]

/-- Termwise comparison for the actual rejection charged to its unique
coordinate tuple in the full joint sample. -/
theorem actual_rejected_contribution (x : ℝ) (sample : Fin (sortedPrimes x).length → ℝ)
    (s : ℝ) (upper : Bool) (ps : List ℕ) (hps : ps.Pairwise (· > ·))
    (hp : ∀ p ∈ ps, p ∈ primeInterval 23 x) (n : ℕ) (w t : List ℕ)
    (hw : (w,t) ∈ firstRejectedWords (labelPasses (sampleLabel x sample) s) upper ps [])
    (hlen : w.length = n+1) :
    let a := wordTuple x (n+1) w hlen (fun p h => hp p ((firstRejected_sublist _ _ _ _ _ hw).subset h))
    StrictMono a ∧ (n+1)%2 = (if upper then 1 else 0) ∧
    (fun k => sample (a k)) ∈ UpperMassProof.firstRejection n s ∧
    firstRejectedMass primeDensity (w,t) / UpperMass.sieveProduct primeDensity ps ≤
      UpperMassProof.prefixCoefficient (indexedDensity x) (fun k => (a k).val) := by
  dsimp only
  have hsub := firstRejected_sublist _ _ _ _ _ hw
  have hpw : ∀ p ∈ w, p ∈ primeInterval 23 x := fun p h => hp p (hsub.subset h)
  let a := wordTuple x (n+1) w hlen hpw
  have hdec := wordTuple_decodes x (n+1) w hlen hpw
  have hfirst := actual_firstRejection n (fun k => primeAt x (a k))
    (sampleLabel x sample) s upper ps t (by simpa only [a,hdec] using hw)
  have hproj (k) := sample_projects x sample (n+1) w hlen hpw k
  have hev : (fun k => sample (a k)) ∈ UpperMassProof.firstRejection n s := by
    simpa only [a,hproj] using hfirst.1
  refine ⟨wordTuple_strict x _ w hlen hpw (hps.sublist hsub),hfirst.2,hev,?_⟩
  obtain ⟨earlier,p,i,he,hi,hip,hbound⟩ := firstRejectedWeight_le x _ upper ps w t hps hp hw
  have hlen' : earlier.length = n := by rw [he] at hlen; simpa using hlen
  have helast : primeAt x (a (Fin.last n)) = p := by
    unfold a wordTuple
    simp only [primeAt_index,Fin.val_last]
    simp only [he,←hlen']
    simp [List.getElem_append_right]
  have hii : (a (Fin.last n)).val = i := by
    rcases lt_trichotomy (a (Fin.last n)).val i with h | h | h
    · have hh := primeAt_descends x _ _ hi h
      rw [hip,helast] at hh
      exact (lt_irrefl _ hh).elim
    · exact h
    · have hh := primeAt_descends x _ _ (a (Fin.last n)).isLt h
      rw [hip,helast] at hh
      exact (lt_irrefl _ hh).elim
  have hprod : (w.map primeDensity).prod = ∏ k, indexedDensity x (a k) := by
    rw [← hdec,List.map_ofFn,List.prod_ofFn]
    rfl
  rw [hprod,← hii] at hbound
  exact hbound.trans_eq (by
    rw [Fin.prod_univ_castSucc,UpperMassProof.prefixCoefficient]
    ring)

end
end ChenSections.UpperSupportProof
