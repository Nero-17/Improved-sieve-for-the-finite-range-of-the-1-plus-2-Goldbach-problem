import ChenSections.Section4WindowHarmonic

namespace ChenSections.Section4Windows
open Finset Real SharedWindows SquarefreeCharacters PrimitiveCharacters
open scoped Classical
noncomputable section

private theorem mixed_at_one (n : ℕ) [NeZero n] :
    mixedFamily n 1 = (univ : Finset (DirichletCharacter ℂ (n*1))) := by
  classical
  letI : DecidableEq (DirichletCharacter ℂ (n*1)) := fun x y => Classical.propDecidable (x=y)
  apply Finset.eq_univ_of_forall
  intro ξ
  obtain ⟨⟨χ,ψ⟩,h⟩ := (glue_bijective (Nat.coprime_one_right n)).surjective ξ
  have hp : ψ.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    exact Nat.eq_one_of_dvd_one ψ.conductor_dvd_level
  have hψ : ψ ∈ primitiveFamily 1 := by
    unfold primitiveFamily
    exact mem_filter.mpr ⟨mem_univ _,hp⟩
  rw [←h]
  exact Finset.mem_image_of_mem (glue n 1) (mem_product.mpr ⟨mem_univ χ,hψ⟩)

theorem all_prime_window {n : ℕ} [NeZero n] (ho : Odd n)
    (s : Finset ℕ) (w : ℝ → ℝ) (τ : ℝ) {a b H : ℝ} (hab : a≤b)
    (hs : ∀ p∈s, p.Prime ∧ Odd p ∧ a≤log p ∧ log p≤b)
    (hm : ∑p∈s, (w (log p))^2/(p:ℝ) ≤ H) :
    (∑ χ : DirichletCharacter ℂ n, ‖primeColumn s w τ χ‖^2)/(n.totient:ℝ) ≤
      H + H*(exp b-exp a)/(2*n) := by
  have h := mixed_prime_window (u:=1) (v:=n) (by simp) ho (by decide) (Nat.coprime_one_right n)
    s w τ hab hs hm
  rw [mixed_at_one] at h
  let total (k : ℕ) [NeZero k] := ∑ χ : DirichletCharacter ℂ k, ‖primeColumn s w τ χ‖^2
  have ht : total (n*1) = total n := by simp only [Nat.mul_one]
  change total (n*1)/_ ≤ _ at h
  rw [ht] at h
  simpa [density,correction,div_div,mul_comm (n:ℝ) 2] using h

def logPrimeWindow (a b : ℝ) : Finset ℕ :=
  (range (⌊exp b⌋₊+1)).filter fun p => p.Prime ∧ a≤log p ∧ log p≤b

theorem window_mem {a b : ℝ} {p : ℕ} :
    p ∈ logPrimeWindow a b ↔ p.Prime ∧ a≤log p ∧ log p≤b := by
  constructor
  · intro h; exact (mem_filter.mp h).2
  · intro h
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_,h⟩
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    have hp : 0<(p:ℝ) := by exact_mod_cast h.1.pos
    simpa only [exp_log hp] using exp_le_exp.mpr h.2.2

/-- The full-character average for the actual unweighted log prime interval.
The diagonal and square-root spacing constants are independent, allowing
both to be rounded up exactly as in the linear-cell verifier. -/
theorem linear_character_square_on (hψ : UpperSupportProof.IntegratedPsiBound)
    {a b H B : ℝ} (ha : 0<a) (hcut : 23≤exp a) (hab : a≤b)
    (hH : log (b/a)+endpointError 0.44 a+endpointError 0.48 b ≤ H)
    (hB : H*exp b/2 ≤ B)
    (s : Finset ℕ) (hs' : s ⊆ logPrimeWindow a b)
    {n : ℕ} [NeZero n] (ho : Odd n) (τ : ℝ) :
    (∑ χ : DirichletCharacter ℂ n, ‖primeColumn s (fun _=>1) τ χ‖^2)/(n.totient:ℝ) ≤
      H+B/n := by
  have hs := fun p (hp : p∈s) => window_mem.mp (hs' hp)
  have hmass := (closed_harmonic hψ ha hcut hab _ hs).trans hH
  have hnonneg : 0≤∑p∈s, 1/(p:ℝ) := sum_nonneg (fun _ _ => by positivity)
  have hH0 : 0≤H := hnonneg.trans hmass
  have hh := all_prime_window ho s (fun _=>1) τ hab
    (fun p hp => by
      obtain ⟨hpr,hlo,hhi⟩ := hs p hp
      have hp0 : 0<(p:ℝ) := by exact_mod_cast hpr.pos
      have hpx : exp a ≤ (p:ℝ) := by simpa only [exp_log hp0] using exp_le_exp.mpr hlo
      have hn : p≠2 := by intro he; rw [he] at hpx; norm_num at hpx; linarith
      exact ⟨hpr,hpr.odd_of_ne_two hn,hlo,hhi⟩)
    (by simpa using hmass)
  apply hh.trans
  apply add_le_add le_rfl
  rw [←div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ hB
  gcongr
  linarith [exp_pos a]

theorem linear_character_square (hψ : UpperSupportProof.IntegratedPsiBound)
    {a b H B : ℝ} (ha : 0<a) (hcut : 23≤exp a) (hab : a≤b)
    (hH : log (b/a)+endpointError 0.44 a+endpointError 0.48 b ≤ H)
    (hB : H*exp b/2 ≤ B) {n : ℕ} [NeZero n] (ho : Odd n) (τ : ℝ) :
    (∑ χ : DirichletCharacter ℂ n, ‖primeColumn (logPrimeWindow a b) (fun _=>1) τ χ‖^2)/(n.totient:ℝ) ≤
      H+B/n :=
  linear_character_square_on hψ ha hcut hab hH hB _ Subset.rfl ho τ

end
end ChenSections.Section4Windows
