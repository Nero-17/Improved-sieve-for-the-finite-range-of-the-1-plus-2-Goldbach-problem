import ChenSections.UpperErrorLowCharacter
import ChenSections.SharedWindowsTailConductor
import ChenSections.SharedWindowsTailHarmonic
import ChenSections.UpperProduct

namespace ChenSections.UpperBranchLowConductor
open Real Finset DirichletCharacter PrimitiveCharacters TailConductor UpperErrorRect UpperErrorProjection
open UpperErrorLowCharacter UpperProduct
open scoped Classical

/-- Exact integer supports of the two columns, also used for the
large-conductor estimate. -/
theorem column_supports (N : ℕ) (Z Y y : ℝ) :
    primeColumn N Z Y ⊆ Finset.Icc 1 ⌊Y⌋₊ ∧
    semiprimeColumn N Z y ⊆ Finset.Icc 1 ⌊(N:ℝ)/Z⌋₊ := by
  constructor
  · intro q hq
    obtain ⟨_,hp,_,hu⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨hp.pos,Nat.le_floor hu.le⟩
  · intro n hn
    obtain ⟨_,hu,r,w,hr,hw,_,_,rfl⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨Nat.mul_pos hr.pos hw.pos,Nat.le_floor hu⟩

private theorem masked_column (S : Finset ℕ) (s : ℕ) {r : ℕ} (χ : DirichletCharacter ℂ r) :
    column S (fun n:ℕ => (n:ℤ)) (mask s (fun n:ℕ => (n:ℤ)) (fun _ => 1)) χ =
    characterColumn (S.filter (fun n => n.Coprime s)) χ := by
  classical
  unfold column mask characterColumn
  rw [sum_filter]
  apply sum_congr rfl
  intro n hn
  have hc : IsCoprime (n:ℤ) (s:ℤ) ↔ n.Coprime s := by norm_cast
  by_cases h : n.Coprime s <;> simp [hc,h]

/-- Uniform error at an upper endpoint in a coprime residue class,
with a common center for all reduced residue classes of the modulus. -/
def PrimeAPEndpoint (x : ℝ) (r : ℕ) : Prop :=
  ∃ center : ℝ, ∀ b : (ZMod r)ˣ,
    |((residueSlice (primesAtMost x) (b:ZMod r)).card:ℝ)-center| ≤ 0.64*sqrt x*log x

theorem low_conductor_total_of_columns (N H : ℕ) {Z Y y R : ℝ} (A : ℝ)
    (hZ : 1 ≤ Z) (hR : 0 ≤ R) (hH : 10 ≤ log H) (hA : 0≤A)
    (hchar : ∀ (s r : ℕ), 0<s → 1<r → (r:ℝ)<R → ∀ χ ∈ primitiveFamily r,
      ‖characterColumn ((primeColumn N Z Y).filter (fun q => q.Coprime s)) χ‖ ≤ r.totient*A+s.primeFactors.card) :
    (∑ s ∈ cofactors H, ∑ r ∈ (conductors H s).filter (fun r:ℕ => (r:ℝ)<R), primitiveColumnCost
      (primeColumn N Z Y) (semiprimeColumn N Z y) (fun n => (n:ℤ)) (fun n => (n:ℤ))
      (fun _ => 1) (fun _ => 1) s r) ≤
      1.1*((N:ℝ)/Z)*log H*(A*R^2+2*log H*R) := by
  let X := (N:ℝ)/Z
  let M := semiprimeColumn N Z y
  let Q := primeColumn N Z Y
  let F := fun s => (conductors H s).filter (fun r:ℕ => (r:ℝ)<R)
  have hX : 0 ≤ X := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hH0 : 0 ≤ log H := by linarith
  have hF (s r : ℕ) (hr : r ∈ F s) : 1<r ∧ (r:ℝ)<R :=
    ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hr).1).1).1,(mem_filter.mp hr).2⟩
  have hS (s : ℕ) (hs : s ∈ cofactors H) : Squarefree s ∧ Odd s ∧ s ≤ H :=
    ⟨(mem_filter.mp hs).2.1,(mem_filter.mp hs).2.2,(mem_Icc.mp (mem_filter.mp hs).1).2⟩
  have htcard : M.card ≤ ⌊X⌋₊ := by
    simpa [Nat.card_Icc] using card_le_card (column_supports N Z Y y).2
  have htr (s : ℕ) {r : ℕ} (χ : DirichletCharacter ℂ r) :
      ‖column M (fun n:ℕ => (n:ℤ)) (mask s (fun n:ℕ => (n:ℤ)) (fun _ => 1)) χ‖ ≤ X := by
    rw [masked_column]
    unfold characterColumn
    calc
      _ ≤ ∑ n ∈ M.filter (fun n => n.Coprime s), ‖χ (n:ZMod r)‖ := norm_sum_le ..
      _ ≤ ∑ _n ∈ M.filter (fun n => n.Coprime s), (1:ℝ) := sum_le_sum (fun n _ => χ.norm_le_one _)
      _ ≤ X := by
        simp only [sum_const,nsmul_one]
        exact (Nat.cast_le.mpr ((card_filter_le ..).trans htcard)).trans (Nat.floor_le hX)
  have hcost (s : ℕ) (hs : s ∈ cofactors H) (r : ℕ) (hr : r ∈ F s) :
      primitiveColumnCost Q M (fun n => (n:ℤ)) (fun n => (n:ℤ)) (fun _ => 1) (fun _ => 1) s r ≤
        ((R*A+2*log H)*X)/(s.totient:ℝ) := by
    obtain ⟨hr1,hrR⟩ := hF s r hr
    have hspos := (mem_Icc.mp (mem_filter.mp hs).1).1
    let _ : NeZero r := ⟨by omega⟩
    have hfac := UpperProduct.primeFactors_card_le s (by omega)
    have hlog := log_le_log (by exact_mod_cast hspos : 0<(s:ℝ)) (by exact_mod_cast (hS s hs).2.2 : (s:ℝ)≤H)
    have hphi : (r.totient:ℝ) ≤ R := (Nat.cast_le.mpr (Nat.totient_le r)).trans hrR.le
    have hqbound (χ : DirichletCharacter ℂ r) (hc : χ ∈ primitiveFamily r) :
        ‖column Q (fun n:ℕ => (n:ℤ)) (mask s (fun n:ℕ => (n:ℤ)) (fun _ => 1)) χ‖ ≤ R*A+2*log H := by
      rw [masked_column]
      have h := hchar s r hspos hr1 hrR χ hc
      exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hphi hA) (by linarith))
    have hcharcount : (primitiveFamily r).card ≤ r.totient := by
      simpa only [Finset.card_univ,←Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity] using
        card_le_card (subset_univ (primitiveFamily r))
    have htot : 0 < (r.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<r)
    unfold primitiveColumnCost
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply (div_le_iff₀ htot).mpr
    calc
      _ ≤ ∑ _χ ∈ primitiveFamily r, (R*A+2*log H)*X := sum_le_sum (fun χ hχ =>
        mul_le_mul (hqbound χ hχ) (htr s χ) (norm_nonneg _) (by positivity))
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        rw [mul_comm ((R*A+2*log H)*X) _]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcharcount) (by positivity)
  have hcount (s : ℕ) : ((F s).card:ℝ) ≤ R := by
    have hs : F s ⊆ Finset.Icc 1 ⌊R⌋₊ :=
      fun r hr => mem_Icc.mpr ⟨(hF s r hr).1.le,Nat.le_floor (hF s r hr).2.le⟩
    exact (Nat.cast_le.mpr (show (F s).card ≤ ⌊R⌋₊ by simpa [Nat.card_Icc] using card_le_card hs)).trans
      (Nat.floor_le hR)
  have hB : 0 ≤ (R*A+2*log H)*X := by positivity
  have hsum (s : ℕ) (hs : s ∈ cofactors H) :
      (∑ r ∈ F s, primitiveColumnCost Q M (fun n => (n:ℤ)) (fun n => (n:ℤ)) (fun _ => 1) (fun _ => 1) s r) ≤
      ((R*A+2*log H)*X*R)*(1/(s.totient:ℝ)) := by
    apply (sum_le_sum (hcost s hs)).trans
    rw [sum_const,nsmul_eq_mul]
    calc
      _ ≤ R*(((R*A+2*log H)*X)/(s.totient:ℝ)) :=
        mul_le_mul_of_nonneg_right (hcount s) (div_nonneg hB (Nat.cast_nonneg _))
      _ = _ := by ring
  have h := sum_le_sum hsum
  rw [←mul_sum] at h
  apply h.trans
  have hmass := TailHarmonic.odd_reciprocal_totient hH (cofactors H) hS
  exact (mul_le_mul_of_nonneg_left hmass (mul_nonneg hB hR)).trans_eq (by dsimp only [X]; ring)

theorem low_conductor_total (N H : ℕ) {Z Y y R : ℝ}
    (hZ : 1 ≤ Z) (hZY : Z ≤ Y) (hYN : Y ≤ N) (hR : 0 ≤ R) (hH : 10 ≤ log H)
    (hap : ∀ r : ℕ, 1<r → (r:ℝ)<R → PrimeAPEndpoint Z r ∧ PrimeAPEndpoint Y r) :
    (∑ s ∈ cofactors H, ∑ r ∈ (conductors H s).filter (fun r:ℕ => (r:ℝ)<R), primitiveColumnCost
      (primeColumn N Z Y) (semiprimeColumn N Z y) (fun n => (n:ℤ)) (fun n => (n:ℤ))
      (fun _ => 1) (fun _ => 1) s r) ≤
      1.1*((N:ℝ)/Z)*log H*((2+1.28*sqrt Y*log Y)*R^2+2*log H*R) := by
  have hln := log_nonneg (hZ.trans hZY)
  apply low_conductor_total_of_columns N H _ hZ hR hH (by positivity)
  intro s r hs hr hrR χ hc
  let _ : NeZero r := ⟨by omega⟩
  obtain ⟨⟨z0,hz0⟩,⟨y0,hy0⟩⟩ := hap r hr hrR
  have hprim : χ.IsPrimitive := by simpa [primitiveFamily] using hc
  have hne : χ≠1 := by intro h; subst χ; change (1 : DirichletCharacter ℂ r).conductor=r at hprim; rw [conductor_one] at hprim; omega
  exact low_conductor_column N r s hs.ne' χ hne hZ hZY hYN hz0 hy0

end ChenSections.UpperBranchLowConductor
