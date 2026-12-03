import ChenSections.LowerSwitchedProofProjection

/-! The actual ordered sequence of primes on each of the two Mellin rectangles. -/

namespace ChenSections.LowerSwitchedProofFactorization

open LowerSwitchedProof LowerSwitchedProofProjection LowerSwitchedProofMellin
open MeasureTheory Complex
open scoped Classical BigOperators
noncomputable section

def shortPrimes (N : ℕ) (a b : ℝ) : Finset ℕ := (Finset.range N).filter
    (fun q : ℕ => q.Prime ∧ a < Real.log q ∧ Real.log q ≤ b)

def longPrimes (N : ℕ) := (Finset.range N).filter Nat.Prime

def primeColumnTerm {f : ℕ} (χ : DirichletCharacter ℂ f) (N : ℕ) (left : ℝ)
    (q r u : ℕ) : ℂ :=
  χ (q:ZMod f) * ((longWindow left (Real.log r):ℂ)*χ (r:ZMod f)) *
    ((longWindow left (Real.log u):ℂ)*χ (u:ZMod f)) *
    weight ((q:ℝ)*r*u/N)

def characterMass {f : ℕ} (N : ℕ) (χ : DirichletCharacter ℂ f) : ℂ :=
  ∑ t ∈ enlargedTriples N, (amplitude N t:ℂ)*χ (product t : ZMod f)

def primeIntegral {f : ℕ} (N : ℕ) (χ : DirichletCharacter ℂ f) (a b : ℝ) : ℂ :=
  (1/(2*Real.pi):ℝ) • ∫ v : ℝ, transform (critical v) *
    ((N:ℂ)^(critical v) * column (shortPrimes N a b) (fun q => χ (q:ZMod f)) (critical v) *
      (column (longPrimes N) (fun p => (longWindow a (Real.log p):ℂ)*χ (p:ZMod f)) (critical v))^2)

private theorem range_split (N : ℕ) :
    enlargedTriples N =
      (((shortPrimes N (65/16) 9 ∪ shortPrimes N 9 12.625) ×ˢ
        (longPrimes N ×ˢ longPrimes N)).filter fun t : Triple => product t < N) := by
  ext ⟨q,r,u⟩
  simp only [enlargedTriples,shortPrimes,longPrimes,Finset.mem_filter,Finset.mem_product,
    Finset.mem_union,Finset.mem_range]
  constructor
  · rintro ⟨⟨hq,hr,hu⟩,hqp,hrp,hup,hN,hlo,hhi⟩
    refine ⟨⟨?_,⟨hr,hrp⟩,hu,hup⟩,hN⟩
    by_cases h : Real.log q ≤ 9
    · exact Or.inl ⟨hq,hqp,hlo,h⟩
    · exact Or.inr ⟨hq,hqp,lt_of_not_ge h,hhi⟩
  · rintro ⟨⟨hq,⟨hr,hrp⟩,hu,hup⟩,hN⟩
    rcases hq with ⟨hq,hqp,hlo,hhi⟩ | ⟨hq,hqp,hlo,hhi⟩
    · exact ⟨⟨hq,hr,hu⟩,hqp,hrp,hup,hN,hlo,by linarith⟩
    · exact ⟨⟨hq,hr,hu⟩,hqp,hrp,hup,hN,by linarith,hhi⟩

private theorem short_disjoint (N : ℕ) : Disjoint (shortPrimes N (65/16) 9)
    (shortPrimes N 9 12.625) := by
  apply Finset.disjoint_left.mpr
  intro q h₁ h₂
  exact (not_lt_of_ge (Finset.mem_filter.mp h₁).2.2.2) (Finset.mem_filter.mp h₂).2.2.1

private theorem mass_term {N f : ℕ} (hN : 0 < N) (χ : DirichletCharacter ℂ f) (t : Triple)
    (ht : product t < N) : (amplitude N t:ℂ)*χ (product t:ZMod f) =
      ((Real.log N/4:ℝ):ℂ) * primeColumnTerm χ N (shortLeft t.1) t.1 t.2.1 t.2.2 := by
  have hR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hx : (t.1:ℝ)*t.2.1*t.2.2/N ≤ 1 := (div_le_one hR).mpr (by exact_mod_cast ht.le)
  unfold amplitude primeColumnTerm product
  rw [weight_on_interval (by positivity) hx]
  push_cast
  simp only [map_mul]
  ring

private theorem zero_past_cutoff {N f : ℕ} (hN : 0 < N) (χ : DirichletCharacter ℂ f) (t : Triple)
    (ht : ¬product t < N) : primeColumnTerm χ N (shortLeft t.1) t.1 t.2.1 t.2.2 = 0 := by
  have hR : 0 < (N:ℝ) := by exact_mod_cast hN
  have h₁ : 1 ≤ (t.1:ℝ)*t.2.1*t.2.2/N := (one_le_div hR).mpr (by exact_mod_cast le_of_not_gt ht)
  simp [primeColumnTerm,weight_outside h₁]

private theorem single_integral {f N : ℕ} (χ : DirichletCharacter ℂ f) (hN : 0 < N) (a b : ℝ) :
    (∑ q ∈ shortPrimes N a b, ∑ r ∈ longPrimes N, ∑ u ∈ longPrimes N,
        primeColumnTerm χ N a q r u) = primeIntegral N χ a b := by
  apply triple_factorization
  · exact_mod_cast hN
  · intro q hq
    exact (Finset.mem_filter.mp hq).2.1.pos
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.pos

/-- The normalized Mellin identities apply to the actual arithmetic triple
mass, with its two named windows and its original supports. -/
theorem characterMass_eq {f N : ℕ} (χ : DirichletCharacter ℂ f) (hN : 0 < N) :
    characterMass N χ = ((Real.log N/4:ℝ):ℂ) *
      (primeIntegral N χ (65/16) 9 + primeIntegral N χ 9 12.625) := by
  unfold characterMass
  rw [range_split,Finset.sum_filter]
  let Q := shortPrimes N (65/16) 9 ∪ shortPrimes N 9 12.625
  let P := longPrimes N
  calc
    _ = (∑ t ∈ Q ×ˢ (P ×ˢ P), ((Real.log N/4:ℝ):ℂ) *
          primeColumnTerm χ N (shortLeft t.1) t.1 t.2.1 t.2.2) := by
      apply Finset.sum_congr rfl
      intro t ht
      by_cases hm : product t < N
      · rw [ite_eq_left hm,mass_term hN χ t hm]
      · rw [ite_eq_right hm,zero_past_cutoff hN χ t hm,mul_zero]
    _ = _ := by
      rw [←Finset.mul_sum,Finset.sum_product,Finset.sum_union (short_disjoint N)]
      congr 1
      apply congrArg₂ (·+·)
      · rw [←single_integral χ hN]
        apply Finset.sum_congr rfl
        intro q hq
        have h := (Finset.mem_filter.mp hq).2.2.2
        simp [shortLeft,h,P,Finset.sum_product]
      · rw [←single_integral χ hN]
        apply Finset.sum_congr rfl
        intro q hq
        have h := (Finset.mem_filter.mp hq).2.2.1
        simp [shortLeft,not_le_of_gt h,P,Finset.sum_product]

end
end ChenSections.LowerSwitchedProofFactorization
