import ChenSections.UpperErrorLargeSieve
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds

namespace ChenSections.UpperErrorProjection

open scoped BigOperators Classical
noncomputable section

def characterColumn (s : Finset ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ q ∈ s, χ (q : ZMod d)

def congruentPairs (s t : Finset ℕ) (N d : ℕ) : Finset (ℕ × ℕ) :=
  (s ×ˢ t).filter (fun a => Nat.ModEq d (a.1*a.2) N)

theorem rectangle_projector (s t : Finset ℕ) (N d : ℕ) [NeZero d] (hc : N.Coprime d) :
    (∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ *
        characterColumn s χ * characterColumn t χ) =
      (congruentPairs s t N d).card * (d.totient : ℂ) := by
  have hunit := (ZMod.isUnit_iff_coprime N d).mpr hc
  have horth (q n : ℕ) : (∑ χ : DirichletCharacter ℂ d,
      χ (N:ZMod d)⁻¹ * (χ (q:ZMod d) * χ (n:ZMod d))) =
      if Nat.ModEq d (q*n) N then (d.totient:ℂ) else 0 := by
    have hqn (χ : DirichletCharacter ℂ d) : χ (q:ZMod d) * χ (n:ZMod d) = χ ((q*n:ℕ):ZMod d) := by simp
    simp_rw [hqn]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit]
    have hiff : ((N:ZMod d) = ((q*n:ℕ):ZMod d)) ↔ Nat.ModEq d (q*n) N :=
      (ZMod.natCast_eq_natCast_iff N (q*n) d).trans Nat.ModEq.comm
    simp only [hiff]
  calc
    _ = ∑ χ : DirichletCharacter ℂ d, ∑ q ∈ s, ∑ n ∈ t,
          χ (N:ZMod d)⁻¹ * (χ (q:ZMod d) * χ (n:ZMod d)) := by
      apply Finset.sum_congr rfl
      intro χ _
      simp only [characterColumn, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = ∑ q ∈ s,∑ n ∈ t, if Nat.ModEq d (q*n) N then (d.totient:ℂ) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun n _ => horth q n)
    _ = _ := by
      rw [← Finset.sum_product']
      simp [congruentPairs,Finset.sum_ite]

private theorem principalColumn (s : Finset ℕ) (d : ℕ) [NeZero d] :
    characterColumn s (1 : DirichletCharacter ℂ d) =
      ((s.filter (fun q => q.Coprime d)).card : ℂ) := by
  unfold characterColumn
  calc
    _ = ∑ q ∈ s, if q.Coprime d then (1:ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      split_ifs with h
      · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime q d).2 h)
      · exact MulChar.map_nonunit _ (fun u => h ((ZMod.isUnit_iff_coprime q d).1 u))
    _ = _ := by simp

/-- Nonprincipal part after centering at the coprime pairs. The factors χ(N)
have modulus one because the residue N is invertible. -/
theorem rectangle_nonprincipal (s t : Finset ℕ) (N d : ℕ) [NeZero d] (hc : N.Coprime d) :
    |((congruentPairs s t N d).card : ℝ) -
      (s.filter (fun q => q.Coprime d)).card * (t.filter (fun n => n.Coprime d)).card /
        (d.totient:ℝ)| ≤
      (1/(d.totient:ℝ)) * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
        ‖characterColumn s χ‖ * ‖characterColumn t χ‖ := by
  let F (χ : DirichletCharacter ℂ d) :=
    χ (N:ZMod d)⁻¹ * characterColumn s χ * characterColumn t χ
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (DirichletCharacter ℂ d)) F (Finset.mem_univ 1)
  have htotal := rectangle_projector s t N d hc
  change (∑ χ, F χ) = _ at htotal
  have h1 : F 1 = ((s.filter (fun q => q.Coprime d)).card:ℂ) *
      (t.filter (fun n => n.Coprime d)).card := by
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime N d).2 hc
    have hi : IsUnit (N:ZMod d)⁻¹ := by rw [←hu, ZMod.inv_coe_unit]; exact (u⁻¹).isUnit
    dsimp [F]
    rw [MulChar.one_apply hi, one_mul,principalColumn,principalColumn]
  rw [h1,htotal] at hsum
  have hn (χ : DirichletCharacter ℂ d) : ‖F χ‖ ≤ ‖characterColumn s χ‖*‖characterColumn t χ‖ := by
    unfold F
    simp only [norm_mul,mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
  have htriangle := (norm_sum_le ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1) F).trans
    (Finset.sum_le_sum (fun χ _ => hn χ))
  have heq := eq_sub_of_add_eq hsum
  rw [heq] at htriangle
  have hreal : |((congruentPairs s t N d).card : ℝ)*d.totient -
      (s.filter (fun q => q.Coprime d)).card * (t.filter (fun n => n.Coprime d)).card| ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
        ‖characterColumn s χ‖ * ‖characterColumn t χ‖ := by
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] using htriangle
  have hd : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  rw [show ((congruentPairs s t N d).card:ℝ) -
      (s.filter (fun q => q.Coprime d)).card * (t.filter (fun n => n.Coprime d)).card / (d.totient:ℝ) =
      (((congruentPairs s t N d).card:ℝ)*d.totient -
        (s.filter (fun q => q.Coprime d)).card * (t.filter (fun n => n.Coprime d)).card) / (d.totient:ℝ)
      by field_simp, abs_div, abs_of_pos hd]
  rw [one_div, mul_comm (d.totient:ℝ)⁻¹, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hreal hd.le

end
end ChenSections.UpperErrorProjection
