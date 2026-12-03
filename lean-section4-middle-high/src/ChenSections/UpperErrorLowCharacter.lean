import ChenSections.UpperErrorRect
import ChenSections.UpperProduct

namespace ChenSections.UpperErrorLowCharacter

open UpperErrorProjection UpperErrorRect UpperProduct Finset Real
open scoped Classical

noncomputable def residueSlice (s : Finset ℕ) {d : ℕ} (b : ZMod d) :=
  s.filter (fun n : ℕ => (n:ZMod d) = b)

private theorem sum_units {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (f : ZMod d → ℂ) :
    (∑ u : (ZMod d)ˣ, χ u * f u) = ∑ b : ZMod d, χ b * f b := by
  rw [OAI.Ostmann.sum_units_eq_sum_ite (fun b => χ b * f b)]
  apply sum_congr rfl
  intro b _
  by_cases hb : IsUnit b
  · simp [hb]
  · simp [hb,χ.map_nonunit hb]

private theorem character_column_slices {d : ℕ} [NeZero d] (s : Finset ℕ) (χ : DirichletCharacter ℂ d) :
    characterColumn s χ = ∑ u : (ZMod d)ˣ, χ u * ((residueSlice s (u:ZMod d)).card:ℂ) := by
  rw [sum_units χ (fun b => ((residueSlice s b).card:ℂ))]
  have hc (b : ZMod d) : ((residueSlice s b).card:ℂ) =
      s.sum (fun n : ℕ => if (n:ZMod d) = b then 1 else 0) := by
    simp only [residueSlice,Finset.sum_ite,Finset.sum_const,add_zero,nsmul_eq_mul,mul_one,mul_zero]
  simp_rw [hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  simp [mul_ite]

/-- A nonprincipal character cancels the common residue-class center exactly. -/
theorem character_from_AP {d : ℕ} [NeZero d] (s : Finset ℕ) (χ : DirichletCharacter ℂ d)
    (hnon : χ ≠ 1) (center E : ℝ)
    (h : ∀ u : (ZMod d)ˣ, |((residueSlice s (u:ZMod d)).card:ℝ)-center| ≤ E) :
    ‖characterColumn s χ‖ ≤ d.totient*E := by
  have hzero : ∑ u : (ZMod d)ˣ, χ u * (center:ℂ) = 0 := by
    rw [sum_units χ (fun _ => (center:ℂ)),←sum_mul,MulChar.sum_eq_zero_of_ne_one hnon,zero_mul]
  rw [character_column_slices s χ,←sub_zero (∑ u : (ZMod d)ˣ, _),←hzero,←sum_sub_distrib]
  calc
    _ ≤ ∑ u : (ZMod d)ˣ, ‖χ u * ((residueSlice s (u:ZMod d)).card:ℂ) - χ u * center‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _u : (ZMod d)ˣ, E := by
      apply sum_le_sum
      intro u _
      rw [←mul_sub,norm_mul,χ.unit_norm_eq_one,one_mul]
      simpa only [← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h u
    _ = _ := by simp [ZMod.card_units_eq_totient]

/-- Removing prime indices dividing the imprimitive part costs at most ω(s₀). -/
theorem drop_nonunits {d s₀ : ℕ} [NeZero d] (hs₀ : s₀ ≠ 0) (s : Finset ℕ)
    (hprime : ∀ q ∈ s, q.Prime) (χ : DirichletCharacter ℂ d) :
    ‖characterColumn (s.filter (fun q => q.Coprime s₀)) χ‖ ≤
      ‖characterColumn s χ‖ + s₀.primeFactors.card := by
  let bad := s.filter (fun q => ¬q.Coprime s₀)
  have hsub : bad ⊆ s₀.primeFactors := by
    intro q hq
    obtain ⟨hq,hn⟩ := mem_filter.mp hq
    have hp := hprime q hq
    have hqdiv : q ∣ s₀ := by simpa [hp.coprime_iff_not_dvd] using hn
    exact Nat.mem_primeFactors.mpr ⟨hp,hqdiv,hs₀⟩
  have hsum := Finset.sum_filter_add_sum_filter_not s (fun q => q.Coprime s₀)
    (fun q => χ (q:ZMod d))
  change characterColumn _ χ + characterColumn bad χ = characterColumn s χ at hsum
  have hb : ‖characterColumn bad χ‖ ≤ (s₀.primeFactors.card:ℝ) := by
    calc
      _ ≤ ∑ q ∈ bad, ‖χ (q:ZMod d)‖ := norm_sum_le _ _
      _ ≤ ∑ _q ∈ bad, (1:ℝ) := sum_le_sum (fun q _ => χ.norm_le_one _)
      _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast card_le_card hsub
  rw [eq_sub_of_add_eq hsum]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hb)

private theorem strict_closed {d : ℕ} (b : ZMod d) {x : ℝ} (hx : 0 ≤ x) :
    ((residueSlice (primesBelow x) b).card:ℝ) ≤ (residueSlice (primesAtMost x) b).card ∧
    ((residueSlice (primesAtMost x) b).card:ℝ) ≤ (residueSlice (primesBelow x) b).card + 1 := by
  have hsub : residueSlice (primesBelow x) b ⊆ residueSlice (primesAtMost x) b := by
    intro p hp
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    obtain ⟨hprime,hx'⟩ := mem_primesBelow.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hx'.le)),
      hprime⟩,hb⟩
  have hsub' : residueSlice (primesAtMost x) b ⊆ insert ⌊x⌋₊ (residueSlice (primesBelow x) b) := by
    intro p hp
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    obtain ⟨hfloor,hprime⟩ := mem_filter.mp hp
    have hp' := Nat.le_of_lt_succ (mem_range.mp hfloor)
    rcases lt_or_eq_of_le hp' with h | h
    · have hr : (p:ℝ) < ⌊x⌋₊ := by exact_mod_cast h
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_primesBelow.mpr
        ⟨hprime,hr.trans_le (Nat.floor_le hx)⟩,hb⟩)
    · exact mem_insert.mpr (Or.inl h)
  refine ⟨by exact_mod_cast card_le_card hsub,?_⟩
  exact_mod_cast (card_le_card hsub').trans (card_insert_le _ _)

private theorem window_count (N : ℕ) {d : ℕ} (b : ZMod d) {Z Y : ℝ} (hZY : Z ≤ Y) (hYN : Y ≤ N) :
    ((residueSlice (primeColumn N Z Y) b).card:ℝ) =
    (residueSlice (primesBelow Y) b).card - (residueSlice (primesBelow Z) b).card := by
  have hsub : residueSlice (primesBelow Z) b ⊆ residueSlice (primesBelow Y) b := by
    intro p hp
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    have h := mem_primesBelow.mp hp
    exact mem_filter.mpr ⟨mem_primesBelow.mpr ⟨h.1,h.2.trans_le hZY⟩,hb⟩
  have heq : residueSlice (primeColumn N Z Y) b =
      residueSlice (primesBelow Y) b \ residueSlice (primesBelow Z) b := by
    ext p
    simp only [primeColumn,residueSlice,mem_filter,mem_sdiff,mem_primesBelow,mem_range]
    constructor
    · rintro ⟨⟨_,hp,hZ,hY⟩,hr⟩
      exact ⟨⟨⟨hp,hY⟩,hr⟩,fun h => hZ.not_gt h.1.2⟩
    · rintro ⟨⟨⟨hp,hY⟩,hr⟩,hZ⟩
      have hpn : (p:ℝ) < N := hY.trans_le hYN
      exact ⟨⟨by exact_mod_cast hpn,hp,le_of_not_gt (fun hh => hZ ⟨⟨hp,hh⟩,hr⟩),hY⟩,hr⟩
  rw [heq, Finset.card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]

/-- The prime interval in the small-conductor branch, with the omitted
primes of s₀ and both closed-to-strict endpoint costs included. -/
theorem low_conductor_column (N d s₀ : ℕ) [NeZero d] (hs₀ : s₀ ≠ 0)
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) {Z Y centerZ centerY : ℝ}
    (hZ : 1 ≤ Z) (hZY : Z ≤ Y) (hYN : Y ≤ N)
    (hzAP : ∀ b : (ZMod d)ˣ, |((residueSlice (primesAtMost Z) (b:ZMod d)).card:ℝ) - centerZ|
        ≤ 0.64 * sqrt Z * log Z)
    (hyAP : ∀ b : (ZMod d)ˣ, |((residueSlice (primesAtMost Y) (b:ZMod d)).card:ℝ) - centerY|
        ≤ 0.64 * sqrt Y * log Y) :
    ‖characterColumn ((primeColumn N Z Y).filter (fun q => q.Coprime s₀)) χ‖ ≤
      d.totient * (2 + 1.28 * sqrt Y * log Y) + s₀.primeFactors.card := by
  apply (drop_nonunits hs₀ _ (fun q hq => (mem_filter.mp hq).2.1) χ).trans
  apply add_le_add _ le_rfl
  apply character_from_AP _ χ hχ (centerY-centerZ)
  intro b
  rw [window_count N (b:ZMod d) hZY hYN]
  have hz := strict_closed (b:ZMod d) (by linarith : 0 ≤ Z)
  have hy := strict_closed (b:ZMod d) (by linarith : 0 ≤ Y)
  have hmono : 0.64*sqrt Z*log Z ≤ 0.64*sqrt Y*log Y :=
    mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hZY) (by norm_num))
      (log_le_log (by linarith) hZY) (log_nonneg hZ) (by positivity)
  obtain ⟨hzl,hzu⟩ := abs_le.mp (hzAP b)
  obtain ⟨hyl,hyu⟩ := abs_le.mp (hyAP b)
  rw [abs_le]
  constructor <;> linarith [hz.1,hz.2,hy.1,hy.2]

end ChenSections.UpperErrorLowCharacter
