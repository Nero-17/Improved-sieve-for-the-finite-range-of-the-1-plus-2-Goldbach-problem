import ChenSections.UpperSupportProofWeights

namespace ChenSections.UpperSupportProof

noncomputable section

def possibleModuli (ps : List ℕ) : Finset ℕ := (ps.sublists.map List.prod).toFinset

theorem sum_on_possibleModuli (passes : List ℕ → ℕ → Bool) (upper : Bool) (ps : List ℕ)
    (hps : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime) (F : ℕ → ℝ) :
    (∑ d ∈ possibleModuli ps, retainedCoefficient passes upper ps d * F d) =
      ((retainedWords passes upper ps []).map
        (fun w => retainedCoefficient passes upper ps w.prod * F w.prod)).sum := by
  let words := retainedWords passes upper ps []
  have hnd := retained_moduli_nodup passes upper ps [] hps hp
  have hsub : (words.map List.prod).toFinset ⊆ possibleModuli ps := by
    intro d hd
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨w,List.mem_sublists.mpr (retained_sublist passes upper ps [] w hw),rfl⟩)
  rw [← Finset.sum_subset hsub]
  · rw [List.sum_toFinset _ hnd]
    simp [List.map_map,Function.comp_def]
  · intro d _ hd
    have hn : ∀ w ∈ words, w.prod ≠ d := by
      intro w hw he
      exact hd (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,he⟩))
    have he : words.find? (fun w => w.prod == d) = none := by
      apply List.find?_eq_none.mpr
      intro w hw
      simp [hn w hw]
    have hzero : retainedCoefficient passes upper ps d = 0 := by
      unfold retainedCoefficient
      change (match words.find? (fun w => w.prod == d) with
        | none => (0:ℝ) | some w => (-1:ℝ)^w.length) = 0
      rw [he]
    rw [hzero,zero_mul]

def divisibilityIndicator (n p : ℕ) : ℝ := if p ∣ n then 1 else 0

private theorem coprime_list_tail (p : ℕ) (w : List ℕ) (hpp : p.Prime)
    (hp : ∀ q ∈ w, q.Prime) (hn : p ∉ w) : p.Coprime w.prod :=
  hpp.coprime_iff_not_dvd.mpr (fun hd => hn (prime_dvd_list_product p hpp w hp hd))

theorem indicator_product (w : List ℕ) (hw : w.Nodup) (hp : ∀ p ∈ w, p.Prime)
    (n : ℕ) : (w.map (divisibilityIndicator n)).prod = divisibilityIndicator n w.prod := by
  induction w with
  | nil => simp [divisibilityIndicator]
  | cons p w ih =>
    obtain ⟨hn,hw⟩ := List.nodup_cons.mp hw
    have hpt : ∀ q ∈ w, q.Prime := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have hcop := coprime_list_tail p w (hp p (by simp)) hpt hn
    have he : p * w.prod ∣ n ↔ p ∣ n ∧ w.prod ∣ n :=
      ⟨fun hd => ⟨(dvd_mul_right p _).trans hd, (dvd_mul_left w.prod _).trans hd⟩,
       fun ⟨h1,h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    simp only [List.map_cons,List.prod_cons,ih hw hpt,divisibilityIndicator,he]
    split_ifs <;> simp_all

theorem rosser_indicator_sum (passes : List ℕ → ℕ → Bool) (upper : Bool) (ps : List ℕ)
    (hps : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime) (n : ℕ) :
    (∑ d ∈ possibleModuli ps, if d ∣ n then retainedCoefficient passes upper ps d else 0) =
      (if upper then (UpperMass.rosserMass (divisibilityIndicator n) passes ps []).1
       else (UpperMass.rosserMass (divisibilityIndicator n) passes ps []).2) := by
  rw [← mass_from_actual_coefficients (divisibilityIndicator n) passes upper ps hps hp]
  calc
    _ = ∑ d ∈ possibleModuli ps, retainedCoefficient passes upper ps d * divisibilityIndicator n d := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : d ∣ n <;> simp [divisibilityIndicator,h]
    _ = _ := by
      rw [sum_on_possibleModuli passes upper ps hps hp]
      congr 1
      apply List.map_congr_left
      intro w hw
      have hs := retained_sublist passes upper ps [] w hw
      rw [indicator_product w (hps.sublist hs) (fun p h => hp p (hs.subset h))]

theorem sieve_survivor_indicator (ps : List ℕ) (n : ℕ) :
    UpperMass.sieveProduct (divisibilityIndicator n) ps =
      if ∀ p ∈ ps, ¬p ∣ n then 1 else 0 := by
  induction ps with
  | nil => simp [UpperMass.sieveProduct]
  | cons p ps ih =>
    by_cases h : p ∣ n <;> simp [UpperMass.sieveProduct,ih,divisibilityIndicator,h]

theorem pointwise_divisor_sandwich (passes : List ℕ → ℕ → Bool) (ps : List ℕ)
    (hps : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime) (n : ℕ) :
    (∑ d ∈ possibleModuli ps, if d ∣ n then retainedCoefficient passes false ps d else 0) ≤
      (if ∀ p ∈ ps, ¬p ∣ n then 1 else 0) ∧
    (if ∀ p ∈ ps, ¬p ∣ n then 1 else 0) ≤
      ∑ d ∈ possibleModuli ps, if d ∣ n then retainedCoefficient passes true ps d else 0 := by
  rw [rosser_indicator_sum passes false ps hps hp,rosser_indicator_sum passes true ps hps hp,
    ← sieve_survivor_indicator]
  apply UpperMass.rosserSandwich
  · intro p
    unfold divisibilityIndicator
    split <;> norm_num
  · intro p
    unfold divisibilityIndicator
    split <;> norm_num

end
end ChenSections.UpperSupportProof
