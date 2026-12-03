import ChenSections.SectionFourPrimeBand

namespace ChenSections.SectionFour.LargeSieve

open Finset
open scoped BigOperators
noncomputable section

/-- The exact two-integer key in conductor.py. -/
def conductorBin (f : ℕ) : ℕ × ℕ :=
  let base := 2^Nat.log2 f
  (base,8*f/base)

def lowerEdge (b : ℕ×ℕ) : ℝ := (b.2:ℝ)*b.1/8
def upperEdge (b : ℕ×ℕ) : ℝ := ((b.2:ℝ)+1)*b.1/8

theorem conductorBin_bounds (f : ℕ) : lowerEdge (conductorBin f) ≤ (f:ℝ) ∧
    (f:ℝ)<upperEdge (conductorBin f) := by
  let b := 2^Nat.log2 f
  have hb : 0<b := by dsimp [b]; positivity
  have hlo := Nat.div_mul_le_self (8*f) b
  have hhi := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (8*f/b))
  change (↑(8*f/b):ℝ)*(b:ℝ)/8 ≤ f ∧ (f:ℝ)<((↑(8*f/b):ℝ)+1)*(b:ℝ)/8
  constructor
  · rw [div_le_iff₀ (by norm_num),mul_comm (f:ℝ) 8]
    exact_mod_cast hlo
  · rw [lt_div_iff₀ (by norm_num),mul_comm (f:ℝ) 8]
    exact_mod_cast hhi

theorem gcd_class_divides (D : ℕ) (S : Finset ℕ) (g q : ℕ)
    (hq : q ∈ S.filter (fun f => Nat.gcd f D=g)) : g∣q :=
  (mem_filter.mp hq).2 ▸ Nat.gcd_dvd_left q D

/-- Compare the cost of the whole band and the sum of the costs of its
nonempty common-divisor classes. An empty band has no occupied class. -/
theorem pooled_or_gcd_split (D : ℕ) (S : Finset ℕ) (v : ℕ → ℝ)
    (pooled : ℝ) (split : ℕ → ℝ) (hp : (∑ f ∈ S,v f) ≤ pooled)
    (hs : ∀ g ∈ S.image (fun f => Nat.gcd f D),
      (∑ f ∈ S.filter (fun f => Nat.gcd f D=g),v f)≤split g) :
    (∑ f ∈ S,v f) ≤ min pooled (∑ g ∈ S.image (fun f => Nat.gcd f D),split g) := by
  refine le_min hp ?_
  rw [← sum_fiberwise_of_maps_to (fun f hf => mem_image_of_mem (fun f => Nat.gcd f D) hf) v]
  exact sum_le_sum hs

/-- Every occupied bin has its own upper endpoint, pool, and candidate costs. -/
theorem conductor_bin_cost (S : Finset ℕ) (v : ℕ → ℝ) (pool : ℕ×ℕ → ℝ)
    (split : ℕ×ℕ → ℕ → ℝ)
    (hp : ∀ b ∈ S.image conductorBin, (∑ f ∈ S.filter (fun f => conductorBin f=b),v f)≤pool b)
    (hs : ∀ b ∈ S.image conductorBin,
      let members := S.filter (fun f => conductorBin f=b)
      ∀ g ∈ members.image (fun f => Nat.gcd f 1155),
        (∑ f ∈ members.filter (fun f => Nat.gcd f 1155=g),v f) ≤ split b g) :
    (∑ f ∈ S,v f) ≤ ∑ b ∈ S.image conductorBin,
      min (pool b) (∑ g ∈ (S.filter (fun f => conductorBin f=b)).image (fun f => Nat.gcd f 1155), split b g) := by
  rw [←sum_fiberwise_of_maps_to (fun f hf => mem_image_of_mem conductorBin hf) v]
  exact sum_le_sum (fun b hb => pooled_or_gcd_split 1155 _ v (pool b) (split b) (hp b hb) (hs b hb))

/-- Sum the actual primitive character energy, charging each occupied eighth-dyadic
bin the cheaper of its pooled sieve and all of its occupied gcd-class sieves.
Both maxima of weight divided by conductor may vary with the bin. -/
theorem prime_energy_by_bin (S P : Finset ℕ) {A U H : ℝ} (hAU : A≤U)
    (w : ℕ → ℝ) (pool : ℕ×ℕ → ℝ) (split : ℕ×ℕ → ℕ → ℝ)
    (hS : ∀ f ∈ S, 0<f ∧ Nat.Coprime 2 f)
    (hpool : ∀ f ∈ S, 0≤pool (conductorBin f) ∧ w f≤pool (conductorBin f)*f)
    (hsplit : ∀ f ∈ S, 0≤split (conductorBin f) (Nat.gcd f 1155) ∧
      w f≤split (conductorBin f) (Nat.gcd f 1155)*f)
    (family : (f : ℕ) → Finset (DirichletCharacter ℂ f))
    (hf : ∀ f ∈ S, ∀ χ ∈ family f, χ.IsPrimitive)
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ A≤(p:ℝ) ∧ (p:ℝ)≤U)
    (c : ℕ → ℂ) (hc : ∀ p ∈ P, ‖c p‖^2≤1/(p:ℝ)) (hH : (∑ p ∈ P,1/(p:ℝ))≤H) :
    (∑ f ∈ S,w f/f.totient*∑ χ ∈ family f,‖∑ p ∈ P,c p*χ (p:ZMod f)‖^2) ≤
    ∑ b ∈ S.image conductorBin, min (pool b*((U-A)/2+1+(upperEdge b)^2)*H)
      (∑ g ∈ (S.filter (fun f => conductorBin f=b)).image (fun f => Nat.gcd f 1155),
        split b g*((U-A)/2+1+(upperEdge b)^2/g)*H) := by
  classical
  apply conductor_bin_cost S
    (fun f => w f/f.totient*∑ χ ∈ family f,‖∑ p ∈ P,c p*χ (p:ZMod f)‖^2)
    (fun b => pool b*((U-A)/2+1+(upperEdge b)^2)*H)
    (fun b g => split b g*((U-A)/2+1+(upperEdge b)^2/g)*H)
  · intro b hb
    obtain ⟨f₀,hf₀,rfl⟩ := mem_image.mp hb
    have hF : 0<upperEdge (conductorBin f₀) :=
      (Nat.cast_nonneg (α := ℝ) f₀).trans_lt (conductorBin_bounds f₀).2
    have h := prime_band_mean_square (S.filter (fun f => conductorBin f=conductorBin f₀)) P
      (g:=1) (by decide) hF (hpool f₀ hf₀).1 hAU (fun f h => by
        obtain ⟨hs,he⟩ := mem_filter.mp h
        exact ⟨(hS f hs).1,he ▸ (conductorBin_bounds f).2.le,one_dvd _,(hS f hs).2⟩)
      w (fun f h => by
        obtain ⟨hs,he⟩ := mem_filter.mp h
        simpa only [he] using (hpool f hs).2)
      family (fun f h => hf f (mem_filter.mp h).1) hP c hc hH
    simpa only [Nat.cast_one,div_one] using h
  · intro b _
    dsimp only
    intro g hg
    obtain ⟨f₀,hf₀,rfl⟩ := mem_image.mp hg
    obtain ⟨hs₀,hb₀⟩ := mem_filter.mp hf₀
    subst b
    have hF : 0<upperEdge (conductorBin f₀) :=
      (Nat.cast_nonneg (α := ℝ) f₀).trans_lt (conductorBin_bounds f₀).2
    exact prime_band_mean_square _ P (Nat.gcd_pos_of_pos_left _ (hS f₀ hs₀).1) hF
      (hsplit f₀ hs₀).1 hAU (fun f h => by
        obtain ⟨ht,hd⟩ := mem_filter.mp h
        obtain ⟨hs,he⟩ := mem_filter.mp ht
        exact ⟨(hS f hs).1,he ▸ (conductorBin_bounds f).2.le,hd ▸ Nat.gcd_dvd_left f 1155,(hS f hs).2⟩)
      w (fun f h => by
        obtain ⟨ht,hd⟩ := mem_filter.mp h
        obtain ⟨hs,he⟩ := mem_filter.mp ht
        simpa only [he,hd] using (hsplit f hs).2)
      family (fun f h => hf f (mem_filter.mp (mem_filter.mp h).1).1) hP c hc hH

/-- Weighted Cauchy--Schwarz for arbitrary conductor-dependent character
families. Both columns can depend on every conductor and every character. -/
theorem bilinear_cost {C : ℕ → Type*} (S : Finset ℕ) (family : (q : ℕ) → Finset (C q))
    (w : ℕ → ℝ) (hw : ∀ q ∈ S, 0≤w q)
    (a b : (q : ℕ) → C q → ℝ) {A B : ℝ}
    (ha : (∑ q ∈ S, w q*∑ χ ∈ family q, (a q χ)^2) ≤ A)
    (hb : (∑ q ∈ S, w q*∑ χ ∈ family q, (b q χ)^2) ≤ B) :
    (∑ q ∈ S,w q*∑ χ ∈ family q, a q χ*b q χ) ≤ Real.sqrt A*Real.sqrt B := by
  classical
  have hnon (c : (q : ℕ) → C q → ℝ) :
      0 ≤ ∑ q ∈ S, w q*∑ χ ∈ family q,(c q χ)^2 :=
    sum_nonneg fun q hq => mul_nonneg (hw q hq) (sum_nonneg fun _ _ => sq_nonneg _)
  rw [←Real.sqrt_mul ((hnon a).trans ha)]
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (mul_le_mul ha hb (hnon b) ((hnon a).trans ha))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun q hq => mul_nonneg (hw q hq) (sum_nonneg fun _ _ => sq_nonneg _)
  · exact fun q hq => mul_nonneg (hw q hq) (sum_nonneg fun _ _ => sq_nonneg _)
  · intro q _
    have h : (∑ χ ∈ family q, a q χ*b q χ)^2 ≤
        (∑ χ ∈ family q,(a q χ)^2)*(∑ χ ∈ family q,(b q χ)^2) := by
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun _ _ => sq_nonneg _
      · exact fun _ _ => sq_nonneg _
      · exact fun _ _ => le_of_eq (by ring)
    calc
      _ = (w q)^2*(∑ χ ∈ family q, a q χ*b q χ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by ring

def meanSquareFee (mass diagonalMass spacingMass lo F g B diagonal spacing length : ℝ) : ℝ :=
  min (mass*(diagonal+spacing/lo)) (min (diagonalMass*diagonal+spacingMass*spacing)
    ((B*(F^2/g)+B*length)*diagonal))

/-- Select the best of the simultaneous all-character, primitive orthogonality,
and separated large-sieve estimates before taking the square root. -/
theorem mean_square_fee {E mass diagonalMass spacingMass lo F g B diagonal spacing length : ℝ}
    (ha : E ≤ mass*(diagonal+spacing/lo))
    (hp : E ≤ diagonalMass*diagonal+spacingMass*spacing)
    (hl : E ≤ B*(length+F^2/g)*diagonal) :
    E ≤ meanSquareFee mass diagonalMass spacingMass lo F g B diagonal spacing length :=
  le_min ha (le_min hp (hl.trans_eq (by ring)))

end
end ChenSections.SectionFour.LargeSieve
