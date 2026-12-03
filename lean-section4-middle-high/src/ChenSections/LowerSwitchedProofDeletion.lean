import ChenSections.LowerSwitchedProofConductors

/-! Deletion of a sieve prime in absolute primitive-conductor moments. -/

namespace ChenSections.LowerSwitchedProofDeletion

open LowerSwitchedProof LowerSwitchedProofCharacters LowerSwitchedProofConductors
open scoped Classical BigOperators
noncomputable section

/-- Sum of the coefficients of active moduli which contain every prime in f. -/
def upperCoefficient (coeff : Finset ℕ → ℝ) (E f : Finset ℕ) : ℝ :=
  ∑ d ∈ E.powerset, if f ⊆ d then coeff d else 0

theorem remove_prime (coeff : Finset ℕ → ℝ) (E f : Finset ℕ) (p : ℕ) :
    upperCoefficient coeff (E.erase p) f =
      upperCoefficient coeff E f - upperCoefficient coeff E (insert p f) := by
  have he : (E.erase p).powerset = E.powerset.filter (fun d => p ∉ d) := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_powerset]
    constructor
    · intro h
      exact ⟨fun q hq => (Finset.mem_erase.mp (h hq)).2,fun hp => (Finset.mem_erase.mp (h hp)).1 rfl⟩
    · intro h q hq
      exact Finset.mem_erase.mpr ⟨fun eq => h.2 (eq ▸ hq),h.1 hq⟩
  unfold upperCoefficient
  rw [he,Finset.sum_filter,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hp : p ∈ d <;> by_cases hf : f ⊆ d <;> simp [Finset.insert_subset_iff,hp,hf]

def nontrivialMoment (coefficient weight : Finset ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  ∑ f ∈ s.powerset, if f.Nonempty then weight f * |coefficient f| else 0

private theorem powerset_split (F : Finset ℕ → ℝ) {p : ℕ} {E : Finset ℕ} (hp : p ∈ E) :
    (∑ f ∈ E.powerset, F f) =
      ∑ f ∈ (E.erase p).powerset, (F f + F (insert p f)) := by
  let s := E.erase p
  have hn : p ∉ s := Finset.notMem_erase p E
  have he : E = insert p s := (Finset.insert_erase hp).symm
  rw [he] at *
  simp only [Finset.erase_insert hn]
  rw [Finset.powerset_insert,Finset.sum_union,Finset.sum_image,Finset.sum_add_distrib]
  · intro a ha b hb h
    have hna := fun hpa => hn ((Finset.mem_powerset.mp ha) hpa)
    have hnb := fun hpb => hn ((Finset.mem_powerset.mp hb) hpb)
    simpa only [Finset.erase_insert hna,Finset.erase_insert hnb] using congrArg (fun z : Finset ℕ => z.erase p) h
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hb
    exact hn ((Finset.mem_powerset.mp ha) (Finset.mem_insert_self _ _))

/-- One deletion, with a weight whose old entries at f and pf cover the
normalized new entry. The trivial conductor is omitted on both sides. -/
theorem moment_erase_le {p : ℕ} {E : Finset ℕ} (hp : p ∈ E)
    (coeff weight : Finset ℕ → ℝ) {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1)
    (hw : ∀ f ⊆ E, 0 ≤ weight f)
    (hstep : ∀ f ⊆ E.erase p, δ * weight f ≤ weight (insert p f)) :
    δ * nontrivialMoment (upperCoefficient coeff (E.erase p)) weight (E.erase p) ≤
      nontrivialMoment (upperCoefficient coeff E) weight E := by
  unfold nontrivialMoment
  rw [powerset_split _ hp,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f hf
  have hs := Finset.mem_powerset.mp hf
  have hs' := hs.trans (Finset.erase_subset p E)
  have hi := Finset.insert_subset hp hs'
  have hne : (insert p f).Nonempty := Finset.insert_nonempty _ _
  by_cases h : f.Nonempty
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left hne,remove_prime]
    simpa [mul_assoc] using LowerSwitch.conductor_deletion h₀ (hw f hs') h₁ (hstep f hs)
      (coefficient₁:=upperCoefficient coeff E f) (coefficient₂:=upperCoefficient coeff E (insert p f))
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_left hne,mul_zero,zero_add]
    exact mul_nonneg (hw _ hi) (abs_nonneg _)

theorem iterate_deletions (coeff weight : Finset ℕ → ℝ) (δ : ℕ → ℝ) (E R : Finset ℕ)
    (hR : R ⊆ E) (hδ : ∀ p ∈ E, 0 ≤ δ p ∧ δ p ≤ 1)
    (hw : ∀ f ⊆ E, 0 ≤ weight f)
    (hstep : ∀ p ∈ E, ∀ f ⊆ E.erase p, δ p * weight f ≤ weight (insert p f)) :
    (∏ p ∈ R, δ p) * nontrivialMoment (upperCoefficient coeff (E \ R)) weight (E \ R) ≤
      nontrivialMoment (upperCoefficient coeff E) weight E := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert p R hp ih =>
    have hs := fun q (hq : q ∈ R) => hR (Finset.mem_insert_of_mem hq)
    have hpe := hR (Finset.mem_insert_self _ _)
    have hmem : p ∈ E \ R := Finset.mem_sdiff.mpr ⟨hpe,hp⟩
    have hset : E \ insert p R = (E \ R).erase p := by ext q; simp; tauto
    have hsub : (E \ R).erase p ⊆ E.erase p := by
      intro q hq
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hq
      exact Finset.mem_erase.mpr ⟨hne,(Finset.mem_sdiff.mp hm).1⟩
    have he := moment_erase_le hmem coeff weight (hδ _ hpe).1 (hδ _ hpe).2
      (fun f hf => hw f (hf.trans Finset.sdiff_subset))
      (fun f hf => hstep p hpe f (hf.trans hsub))
    have hpos : 0 ≤ ∏ q ∈ R, δ q := Finset.prod_nonneg (fun q hq => (hδ q (hs q hq)).1)
    rw [hset,Finset.prod_insert hp,mul_comm (δ p),mul_assoc]
    exact (mul_le_mul_of_nonneg_left he hpos).trans (ih hs)

def localSurvival (p : ℕ) : ℝ := 1 - 1/((p:ℝ)-1)

def localSpacing (p : ℕ) : ℝ := (2*(p:ℝ)-3)/((p:ℝ)*((p:ℝ)-2))

def primeCost (half : Bool) (p : ℕ) : ℝ :=
  localSurvival p * (((p:ℝ)-1) * (if half then Real.sqrt (localSpacing p) else 1))

def momentWeight (half : Bool) (k : ℕ) (f : Finset ℕ) : ℝ :=
  (∏ p ∈ f, primeCost half p) * (∑ p ∈ f, Real.log (p:ℝ)) ^ k

private theorem survival_limits {p : ℕ} (hp : 3 ≤ p) :
    0 ≤ localSurvival p ∧ localSurvival p ≤ 1 := by
  have hr : (3:ℝ) ≤ p := by exact_mod_cast hp
  unfold localSurvival
  constructor
  · apply sub_nonneg.mpr
    exact (div_le_one (by linarith)).mpr (by linarith)
  · exact sub_le_self _ (div_nonneg zero_le_one (by linarith))

private theorem spacing_limits {p : ℕ} (hp : 3 ≤ p) :
    1/((p:ℝ)-1) ≤ localSpacing p ∧ localSpacing p ≤ 1 := by
  have hr : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hd : 0 < (p:ℝ)*((p:ℝ)-2) := mul_pos (by linarith) (by linarith)
  unfold localSpacing
  constructor
  · apply (div_le_div_iff₀ (by linarith) hd).mpr
    nlinarith only [mul_nonneg (show 0 ≤ (p:ℝ)-3 by linarith) (show 0 ≤ (p:ℝ) by linarith)]
  · apply (div_le_one hd).mpr
    nlinarith only [mul_nonneg (show 0 ≤ (p:ℝ)-3 by linarith) (show 0 ≤ (p:ℝ)-1 by linarith)]

private theorem primeCost_lower (half : Bool) {p : ℕ} (hp : 3 ≤ p) :
    localSurvival p ≤ primeCost half p := by
  have hr : (3:ℝ) ≤ p := by exact_mod_cast hp
  apply le_mul_of_one_le_right (survival_limits hp).1
  cases half with
  | false => simp; linarith
  | true =>
    simp only [ite_true]
    obtain ⟨ht,hu⟩ := spacing_limits hp
    have hpos : 0 ≤ localSpacing p := le_trans (div_nonneg zero_le_one (by linarith)) ht
    have hsq : localSpacing p ≤ Real.sqrt (localSpacing p) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith only [mul_nonneg hpos (sub_nonneg.mpr hu)]
    have ht' := (div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)).mp (ht.trans hsq)
    simpa only [mul_comm] using ht'

private theorem weight_nonneg (half : Bool) (k : ℕ) (E : Finset ℕ) (hE : ∀ p ∈ E, 3 ≤ p) :
    0 ≤ momentWeight half k E := by
  have hlog (p) (hp : p ∈ E) : 0 ≤ Real.log (p:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by have := hE p hp; omega))
  exact mul_nonneg (Finset.prod_nonneg (fun p hp => (survival_limits (hE p hp)).1.trans
    (primeCost_lower half (hE p hp)))) (pow_nonneg (Finset.sum_nonneg hlog) _)

private theorem weight_insert (half : Bool) (k : ℕ) (E f : Finset ℕ) {p : ℕ}
    (hE : ∀ q ∈ E, 3 ≤ q) (hp : p ∈ E) (hf : f ⊆ E.erase p) :
    localSurvival p * momentWeight half k f ≤ momentWeight half k (insert p f) := by
  have hnot (h : p ∈ f) := (Finset.mem_erase.mp (hf h)).1 rfl
  have hsmall q (hq : q ∈ f) := hE q (Finset.mem_erase.mp (hf hq)).2
  have hlog q (hq : q ∈ E) : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ q by have := hE q hq; omega))
  have hsum : 0 ≤ ∑ q ∈ f, Real.log (q:ℝ) :=
    Finset.sum_nonneg (fun q h => hlog q (Finset.mem_erase.mp (hf h)).2)
  have hprod : 0 ≤ ∏ q ∈ f, primeCost half q := Finset.prod_nonneg (fun q h =>
    (survival_limits (hsmall q h)).1.trans (primeCost_lower half (hsmall q h)))
  unfold momentWeight
  rw [Finset.prod_insert hnot,Finset.sum_insert hnot,←mul_assoc]
  apply mul_le_mul (mul_le_mul_of_nonneg_right (primeCost_lower half (hE p hp)) hprod)
    (pow_le_pow_left₀ hsum (le_add_of_nonneg_left (hlog p hp)) k) (pow_nonneg hsum k)
  exact mul_nonneg ((survival_limits (hE p hp)).1.trans (primeCost_lower half (hE p hp))) hprod

/-- The deletion comparison simultaneously covers σ=0 and σ=1/2, every
nonnegative logarithmic moment, and the exclusion of conductor one. -/
theorem sieve_deletion_moment (coeff : Finset ℕ → ℝ) (half : Bool) (k : ℕ)
    (E R : Finset ℕ) (hR : R ⊆ E) (hE : ∀ p ∈ E, 3 ≤ p) :
    (∏ p ∈ R, localSurvival p) *
      nontrivialMoment (upperCoefficient coeff (E \ R)) (momentWeight half k) (E \ R) ≤
      nontrivialMoment (upperCoefficient coeff E) (momentWeight half k) E :=
  iterate_deletions coeff (momentWeight half k) localSurvival E R hR
    (fun p hp => survival_limits (hE p hp))
    (fun f hf => weight_nonneg half k f (fun q hq => hE q (hf hq)))
    (fun _ hp f hf => weight_insert half k E f hE hp hf)

end
end ChenSections.LowerSwitchedProofDeletion
