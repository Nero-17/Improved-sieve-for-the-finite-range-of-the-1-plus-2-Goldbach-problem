import ChenSections.SectionFourQuadraticColumns
import ChenSections.Section4WindowRamps

namespace ChenSections.SectionFour.QuadraticMellin
open Real Complex MeasureTheory ChenMiddle.Conversion LowerSwitchedProofMellin Section4Windows
noncomputable section

def characterTriple {d : ℕ} (χ : DirichletCharacter ℂ d) (N : ℕ) (B : ℝ)
    (Q R U : Finset ℕ) (a b e : ℝ→ℝ) : ℂ :=
  ∑ q∈Q,∑ r∈R,∑ u∈U,χ ((q*r*u:ℕ):ZMod d)*
    ((a (log q)*b (log r)*e (log u)*quadraticProfile B 4 ((q:ℝ)*r*u/N):ℝ):ℂ)

theorem primeColumn_eq_column {d : ℕ} (χ : DirichletCharacter ℂ d) (S : Finset ℕ)
    (a : ℝ→ℝ) (t : ℝ) :
    primeColumn S a t χ=column S (fun p => (a (Real.log p):ℂ)*χ (p:ZMod d)) (critical t) := by
  unfold column primeColumn
  exact Finset.sum_congr rfl (fun p _ => by unfold critical; ring)

theorem characterTriple_eq {d N : ℕ} (χ : DirichletCharacter ℂ d) (hN : 0<N)
    {B : ℝ} (hB : 43≤B) (Q R U : Finset ℕ) (a b e : ℝ→ℝ)
    (hq : ∀ q∈Q,0<q) (hr : ∀ r∈R,0<r) (hu : ∀ u∈U,0<u) :
    characterTriple χ N B Q R U a b e =
      (1/(2*Real.pi):ℝ) • ∫ t : ℝ, transform B (critical t)*((N:ℂ)^(critical t)*
        primeColumn Q a t χ*primeColumn R b t χ*primeColumn U e t χ) := by
  simp_rw [primeColumn_eq_column]
  have h := triple_columns Q R U (fun p => (a (Real.log p):ℂ)*χ (p:ZMod d))
    (fun p => (b (Real.log p):ℂ)*χ (p:ZMod d)) (fun p => (e (Real.log p):ℂ)*χ (p:ZMod d))
    hB (show (0:ℝ)<N by exact_mod_cast hN) hq hr hu
  simp only [Complex.ofReal_natCast] at h
  refine Eq.trans ?_ h
  unfold characterTriple
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro u _
  push_cast
  simp only [map_mul]
  ring

theorem characterTriple_norm {d N : ℕ} (χ : DirichletCharacter ℂ d) (hN : 0<N)
    {B : ℝ} (hB : 43≤B) (Q R U : Finset ℕ) (a b e : ℝ→ℝ)
    (hq : ∀ q∈Q,0<q) (hr : ∀ r∈R,0<r) (hu : ∀ u∈U,0<u) :
    ‖characterTriple χ N B Q R U a b e‖ ≤ Real.sqrt N/(2*Real.pi)*
      ∫ t : ℝ, ‖transform B (critical t)‖*(‖primeColumn Q a t χ‖*
        ‖primeColumn R b t χ‖*‖primeColumn U e t χ‖) := by
  rw [characterTriple_eq χ hN hB Q R U a b e hq hr hu,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have he (t : ℝ) : ‖(N:ℂ)^(critical t)‖=Real.sqrt N := by
    rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hN),
      critical_re,Real.sqrt_eq_rpow]
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans_eq
  simp only [norm_mul,he]
  rw [show (fun t : ℝ => ‖transform B (critical t)‖*(Real.sqrt N*‖primeColumn Q a t χ‖*
      ‖primeColumn R b t χ‖*‖primeColumn U e t χ‖)) =
    fun t : ℝ => Real.sqrt N*(‖transform B (critical t)‖*(‖primeColumn Q a t χ‖*
      ‖primeColumn R b t χ‖*‖primeColumn U e t χ‖)) by funext; ring,integral_const_mul]
  ring

private theorem column_norm_upper {S : Finset ℕ} (a : ℕ → ℂ) (positive : ∀ p ∈ S, 0 < p) (t : ℝ) :
    ‖column S a (critical t)‖ ≤ ∑ p ∈ S, ‖a p‖ * (p : ℝ)^(-(1/2) : ℝ) := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro p present
  rw [norm_mul, ←Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (positive p present)),
    Complex.neg_re, critical_re]

theorem character_integral_integrable {d : ℕ} (χ : DirichletCharacter ℂ d) {B : ℝ} (lower : 43 ≤ B)
    (Q R U : Finset ℕ) (a b e : ℝ → ℝ)
    (first_positive : ∀ p ∈ Q, 0 < p) (middle_positive : ∀ p ∈ R, 0 < p)
    (last_positive : ∀ p ∈ U, 0 < p) :
    Integrable (fun t => ‖transform B (critical t)‖ *
      (‖primeColumn Q a t χ‖ * ‖primeColumn R b t χ‖ * ‖primeColumn U e t χ‖)) := by
  let coefficients (weight : ℝ → ℝ) (p : ℕ) := (weight (Real.log p) : ℂ) * χ (p : ZMod d)
  let bound (S : Finset ℕ) (weight : ℝ → ℝ) := ∑ p ∈ S, ‖coefficients weight p‖ * (p : ℝ)^(-(1/2) : ℝ)
  have nonnegative (S : Finset ℕ) (weight : ℝ → ℝ) : 0 ≤ bound S weight := by unfold bound; positivity
  simp_rw [primeColumn_eq_column]
  change Integrable (fun t => ‖transform B (critical t)‖ *
    (‖column Q (coefficients a) (critical t)‖ * ‖column R (coefficients b) (critical t)‖ *
      ‖column U (coefficients e) (critical t)‖))
  apply ((integrable_transform lower).norm.mul_const (bound Q a * bound R b * bound U e)).mono'
    (((continuous_transform B).norm.mul (((continuous_column_on_line Q (coefficients a) first_positive).norm.mul
      (continuous_column_on_line R (coefficients b) middle_positive).norm).mul
        (continuous_column_on_line U (coefficients e) last_positive).norm)).aestronglyMeasurable)
  filter_upwards with t
  simp only [Pi.mul_apply]
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact mul_le_mul (mul_le_mul (column_norm_upper (coefficients a) first_positive t)
    (column_norm_upper (coefficients b) middle_positive t) (norm_nonneg _) (nonnegative _ _))
    (column_norm_upper (coefficients e) last_positive t) (norm_nonneg _)
    (mul_nonneg (nonnegative _ _) (nonnegative _ _))

/-- Take the norms of a finite true family of quadratic character sums and
integrate the three prime columns before summing over moduli. -/
theorem character_family_norm {d N : ℕ} (chars : Finset (DirichletCharacter ℂ d)) (positive : 0 < N)
    {B : ℝ} (lower : 43 ≤ B) (Q R U : Finset ℕ) (a b e : ℝ → ℝ)
    (first_positive : ∀ p ∈ Q, 0 < p) (middle_positive : ∀ p ∈ R, 0 < p)
    (last_positive : ∀ p ∈ U, 0 < p) :
    (∑ χ ∈ chars, ‖characterTriple χ N B Q R U a b e‖) / (d.totient : ℝ) ≤
      Real.sqrt (N : ℝ) * ((∫ t : ℝ, ‖transform B (critical t)‖ *
        ((∑ χ ∈ chars, ‖primeColumn Q a t χ‖ * ‖primeColumn R b t χ‖ *
          ‖primeColumn U e t χ‖) / (d.totient : ℝ))) / (2*Real.pi)) := by
  let integrand (χ : DirichletCharacter ℂ d) (t : ℝ) := ‖transform B (critical t)‖ *
    (‖primeColumn Q a t χ‖ * ‖primeColumn R b t χ‖ * ‖primeColumn U e t χ‖)
  have integrable (χ : DirichletCharacter ℂ d) : Integrable (integrand χ) :=
    character_integral_integrable χ lower Q R U a b e first_positive middle_positive last_positive
  have split_sum (t : ℝ) : ‖transform B (critical t)‖ *
      ((∑ χ ∈ chars, ‖primeColumn Q a t χ‖ * ‖primeColumn R b t χ‖ * ‖primeColumn U e t χ‖) /
        (d.totient : ℝ)) = (∑ χ ∈ chars, integrand χ t) / (d.totient : ℝ) := by
    rw [← mul_div_assoc, Finset.mul_sum]
  simp_rw [split_sum, div_eq_mul_inv _ (d.totient : ℝ)]
  rw [integral_mul_const, integral_finsetSum chars (fun χ _ => integrable χ)]
  have norm_sum := Finset.sum_le_sum (s := chars) (fun χ _ =>
    characterTriple_norm χ positive lower Q R U a b e first_positive middle_positive last_positive)
  rw [← Finset.mul_sum] at norm_sum
  exact (mul_le_mul_of_nonneg_right norm_sum (by positivity : 0 ≤ (d.totient : ℝ)⁻¹)).trans_eq (by ring)

#print axioms character_family_norm

end
end ChenSections.SectionFour.QuadraticMellin
