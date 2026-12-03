import ChenSections.UpperBranchLowConductor

namespace ChenSections.UpperBranchCharacterWindow
open Real Finset UpperProduct UpperErrorProjection UpperErrorRect UpperErrorLowCharacter PrimitiveCharacters
open scoped Classical

private theorem mem_closed {x : ℝ} {p : ℕ} (hx : 0≤x) :
    p ∈ primesAtMost x ↔ p.Prime ∧ (p:ℝ)≤x := by
  simp [primesAtMost,Nat.le_floor_iff hx,and_comm]

private theorem strict_prefix {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (x : ℝ) (hx : 0≤x) : ‖characterColumn (primesBelow x) χ‖ ≤ ‖characterColumn (primesAtMost x) χ‖+1 := by
  have hsub : primesBelow x ⊆ primesAtMost x := by
    intro p hp
    obtain ⟨hpr,hpx⟩ := mem_primesBelow.mp hp
    exact (mem_closed hx).mpr ⟨hpr,hpx.le⟩
  have hone : ((primesAtMost x) \ primesBelow x).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    have loc {n : ℕ} (hn : n ∈ primesAtMost x \ primesBelow x) : (n:ℝ)=x := by
      obtain ⟨hmem,hnot⟩ := mem_sdiff.mp hn
      obtain ⟨hpr,hle⟩ := (mem_closed hx).mp hmem
      exact le_antisymm hle (le_of_not_gt (fun h => hnot (mem_primesBelow.mpr ⟨hpr,h⟩)))
    exact_mod_cast (loc hp).trans (loc hq).symm
  have hadd := Finset.sum_sdiff hsub (f:=fun n : ℕ => χ (n:ZMod r))
  change characterColumn (primesAtMost x \ primesBelow x) χ + characterColumn (primesBelow x) χ =
    characterColumn (primesAtMost x) χ at hadd
  have hnorm : ‖characterColumn (primesAtMost x \ primesBelow x) χ‖ ≤ 1 := by
    unfold characterColumn
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (s:=primesAtMost x \ primesBelow x) (fun p hp => χ.norm_le_one (p:ZMod r))).trans
    simpa using (Nat.cast_le.mpr hone : (((primesAtMost x) \ primesBelow x).card:ℝ) ≤ (1:ℕ))
  rw [show characterColumn (primesBelow x) χ = characterColumn (primesAtMost x) χ -
    characterColumn (primesAtMost x \ primesBelow x) χ by rw [←hadd]; abel]
  exact (norm_sub_le ..).trans (add_le_add le_rfl hnorm)

/-- A direct character estimate for the closed prime prefixes at both
endpoints controls the actual half-open q column of each rectangle. -/
theorem rectangle_character_bound (N r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    {Z Y : ℝ} (hZ : 1≤Z) (hZY : Z≤Y) (hYN : Y≤N)
    (hleft : ‖characterColumn (primesAtMost Z) χ‖ ≤ 5*√Z*log Z)
    (hright : ‖characterColumn (primesAtMost Y) χ‖ ≤ 5*√Y*log Y) :
    ‖characterColumn (primeColumn N Z Y) χ‖ ≤ 2+10*√Y*log Y := by
  have hsub : primesBelow Z ⊆ primesBelow Y := fun p hp =>
    mem_primesBelow.mpr ⟨(mem_primesBelow.mp hp).1,(mem_primesBelow.mp hp).2.trans_le hZY⟩
  have heq : primeColumn N Z Y = primesBelow Y \ primesBelow Z := by
    ext p
    simp only [primeColumn,mem_filter,mem_range,mem_sdiff,mem_primesBelow]
    constructor
    · rintro ⟨_,hp,hz,hy⟩
      exact ⟨⟨hp,hy⟩,fun h => (not_lt_of_ge hz) h.2⟩
    · rintro ⟨⟨hp,hy⟩,hnot⟩
      exact ⟨by exact_mod_cast hy.trans_le hYN,hp,le_of_not_gt (fun h => hnot ⟨hp,h⟩),hy⟩
  have hadd := Finset.sum_sdiff hsub (f:=fun n : ℕ => χ (n:ZMod r))
  change characterColumn (primesBelow Y \ primesBelow Z) χ + characterColumn (primesBelow Z) χ =
    characterColumn (primesBelow Y) χ at hadd
  rw [heq,show characterColumn (primesBelow Y \ primesBelow Z) χ =
    characterColumn (primesBelow Y) χ-characterColumn (primesBelow Z) χ by rw [←hadd]; abel]
  apply (norm_sub_le ..).trans
  have hmono : 5*√Z*log Z ≤ 5*√Y*log Y := mul_le_mul
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hZY) (by norm_num)) (log_le_log (by linarith) hZY)
    (log_nonneg hZ) (by positivity)
  linarith only [strict_prefix χ Z (by linarith),strict_prefix χ Y (by linarith),hleft,hright,hmono]

def CharacterWindows (N : ℕ) (L : ℝ) : Prop :=
  ∀ (Z Y : ℝ), exp (0.089*L)≤Z → Z≤Y → Y≤N → ∀ (s r : ℕ), 0<s → 1<r → (r:ℝ)^2≤Z →
    ∀ χ ∈ primitiveFamily r, ‖characterColumn ((primeColumn N Z Y).filter (fun q => q.Coprime s)) χ‖ ≤
      r.totient*(2+10*sqrt Y*log Y)+s.primeFactors.card

theorem windows_of_prefix (N : ℕ) {L : ℝ} (hL : 4600≤L)
    (hp : ∀ (x:ℝ) (r:ℕ), exp (0.089*L)≤x → x≤N → 1<r → (r:ℝ)^2≤x →
      ∀ χ : DirichletCharacter ℂ r, χ≠1 → ‖characterColumn (primesAtMost x) χ‖≤5*√x*log x) :
    CharacterWindows N L := by
  intro Z Y hz hZY hYN s r hs hr hrZ χ hχ
  let _ : NeZero r := ⟨by omega⟩
  have hZ : 1≤Z := (one_le_exp (by linarith : 0≤0.089*L)).trans hz
  have hprim : χ.IsPrimitive := by simpa [primitiveFamily] using hχ
  have hne : χ≠1 := by intro h; subst χ; change (1:DirichletCharacter ℂ r).conductor=r at hprim; rw [DirichletCharacter.conductor_one] at hprim; omega
  have h := rectangle_character_bound N r χ hZ hZY hYN
    (hp Z r hz (hZY.trans hYN) hr hrZ χ hne) (hp Y r (hz.trans hZY) hYN hr (hrZ.trans hZY) χ hne)
  have hdrop := drop_nonunits hs.ne' (primeColumn N Z Y) (fun q hq => (mem_filter.mp hq).2.1) χ
  apply hdrop.trans
  apply add_le_add _ le_rfl
  apply h.trans
  have hph : (1:ℝ)≤r.totient := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0<r))
  exact le_mul_of_one_le_left (by have := log_nonneg (hZ.trans hZY); positivity) hph

end ChenSections.UpperBranchCharacterWindow
