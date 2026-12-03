import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Shared estimates in §2 (shared-estimates.tex), at manuscript revision ccdf086.
The inequalities below are statements about the actual scalar kernels and constants.
In the zero-sum estimate the analytic Hadamard, archimedean and Euler-product
bounds appear explicitly as hypotheses. -/

namespace ChenSections.SharedAnalysis

noncomputable section

/-- Mellin transform of the actual compactly supported quadratic weight. -/
theorem quadraticMellin {s : ℂ} (hs : -1 < s.re) :
    HasMellin ((Set.Ioc 0 1).indicator fun t : ℝ => (t : ℂ) * (1 - t)) s
      (1 / ((s + 1) * (s + 2))) := by
  have ha := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have hb := hasMellin_cpow_Ioc (2 : ℂ) (s := s) (by simp; linarith)
  have hsub := hasMellin_sub ha.1 hb.1
  rw [ha.2, hb.2] at hsub
  have hn₁ : s + 1 ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have hn₂ : s + 2 ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  convert hsub using 1
  · funext t
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1 <;> simp [ht]
    ring
  · field_simp [hn₁, hn₂]
    ring

/-- Squared modulus of the denominator of the quadratic Mellin transform, on
the critical line. -/
def denominatorSquared (ordinate : ℝ) : ℝ :=
  (ordinate ^ 2 + (3 / 2 : ℝ) ^ 2) * (ordinate ^ 2 + (5 / 2 : ℝ) ^ 2)

theorem quadraticDenominator (ordinate : ℝ) :
    ordinate ^ 2 + 15 / 4 ≤ Real.sqrt (denominatorSquared ordinate) := by
  calc
    _ = Real.sqrt ((ordinate ^ 2 + 15 / 4) ^ 2) :=
      (Real.sqrt_sq (by positivity)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by unfold denominatorSquared; nlinarith [sq_nonneg ordinate])

/-- The comparison with 100/193 times the Poisson kernel of parameter 1.93. -/
theorem mellinPoissonComparison (ordinate : ℝ) :
    1 / Real.sqrt (denominatorSquared ordinate) ≤
      (100 / 193 : ℝ) * ((193 / 100) / ((193 / 100) ^ 2 + ordinate ^ 2)) := by
  have hs := quadraticDenominator ordinate
  have hrecip : 1 / Real.sqrt (denominatorSquared ordinate) ≤
      1 / ((193 / 100 : ℝ) ^ 2 + ordinate ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  convert hrecip using 1
  ring

/-- Pointwise zero contribution in the original complex notation. -/
theorem complexMellinPoissonComparison {ρ : ℂ} (hr : ρ.re = 1/2) :
    1 / ‖(ρ + 1) * (ρ + 2)‖ ≤
      (100 / 193 : ℝ) * ((((243 / 100 : ℝ) : ℂ) - ρ)⁻¹).re := by
  have hn : ‖(ρ + 1) * (ρ + 2)‖ = Real.sqrt (denominatorSquared ρ.im) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    congr 1
    rw [norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply, hr, denominatorSquared]
    ring
  rw [hn, Complex.inv_re]
  convert mellinPoissonComparison ρ.im using 1
  norm_num [Complex.normSq_apply, hr]
  ring

/-- Positive real/imaginary-coordinate denominators of the shifted kernels.
The exact identity is used to bound the real part of their quotient. -/
theorem shiftedKernelIdentity (shift ordinate : ℝ) :
    (15 / 4 - ordinate ^ 2) *
        ((shift + 3 / 2) * (shift + 5 / 2) - ordinate ^ 2) +
      (4 * ordinate) * ((2 * shift + 4) * ordinate) -
      ((15 / 4 - ordinate ^ 2) ^ 2 + (4 * ordinate) ^ 2) =
    (15 / 4) * shift * (shift + 4) + shift * (4 - shift) * ordinate ^ 2 := by
  ring

theorem shiftedKernelNumerator_nonneg (shift ordinate : ℝ)
    (h₀ : 0 ≤ shift) (h₄ : shift ≤ 4) :
    0 ≤ (15 / 4 - ordinate ^ 2) *
        ((shift + 3 / 2) * (shift + 5 / 2) - ordinate ^ 2) +
      (4 * ordinate) * ((2 * shift + 4) * ordinate) -
      ((15 / 4 - ordinate ^ 2) ^ 2 + (4 * ordinate) ^ 2) := by
  rw [shiftedKernelIdentity]
  have : 0 ≤ 4 - shift := sub_nonneg.mpr h₄
  positivity

/-- The archimedean constant after the digamma bound, using a Taylor
upper enclosure for the exponential at 0.6045. -/
theorem archimedeanConstant :
    (1 / 2 : ℝ) * Real.log (343 / 628) - 1 / (2 * (343 / 100)) < -(448 / 1000) := by
  have he := Real.exp_bound' (x := (6045 / 10000 : ℝ)) (by norm_num) (by norm_num)
    (n := 7) (by decide)
  have hratio : Real.exp (6045 / 10000 : ℝ) ≤ 628 / 343 := by
    refine he.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hlog := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 628 / 343)).2 hratio
  rw [show (343 / 628 : ℝ) = (628 / 343 : ℝ)⁻¹ by norm_num, Real.log_inv]
  linarith


private theorem inversePowerEnclosure {x lower upper : ℝ} (hx : 0 < x)
    (hl : 0 ≤ lower) (hu : 0 ≤ upper)
    (h₁ : lower ^ 100 ≤ 1 / x ^ 243) (h₂ : 1 / x ^ 243 ≤ upper ^ 100) :
    lower ≤ x ^ (-243 / 100 : ℝ) ∧ x ^ (-243 / 100 : ℝ) ≤ upper := by
  have he : (x ^ (-243 / 100 : ℝ)) ^ (100 : ℕ) = 1 / x ^ (243 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num [Real.rpow_neg hx.le, one_div]
  have hp := Real.rpow_nonneg hx.le (-243 / 100 : ℝ)
  constructor
  · apply (pow_le_pow_iff_left₀ hl hp (by decide : (100 : ℕ) ≠ 0)).mp
    rwa [he]
  · apply (pow_le_pow_iff_left₀ hp hu (by decide : (100 : ℕ) ≠ 0)).mp
    rwa [he]

private theorem finiteLogUpper {x upper : ℝ} (hx : 0 < x) (hu : 0 ≤ upper)
    (h : x ≤ ∑ k ∈ Finset.range 16, upper ^ k / k.factorial) :
    Real.log x ≤ upper :=
  (Real.log_le_iff_le_exp hx).2 (h.trans (Real.sum_le_exp_of_nonneg hu 16))

/-- The integral-comparison quotient for -ζ'/ζ(2.43).
The factors 6 and 7 in the remainder terms rewrite x^(1-σ) as x*x^(-σ). -/
def eulerComparisonQuotient : ℝ :=
    (Real.log 2 * (2 : ℝ) ^ (-243 / 100 : ℝ) +
       Real.log 3 * (3 : ℝ) ^ (-243 / 100 : ℝ) +
       Real.log 4 * (4 : ℝ) ^ (-243 / 100 : ℝ) +
       Real.log 5 * (5 : ℝ) ^ (-243 / 100 : ℝ) +
       Real.log 6 * (6 : ℝ) ^ (-243 / 100 : ℝ) +
       6 * (6 : ℝ) ^ (-243 / 100 : ℝ) * (Real.log 6 / (143/100) + 1 / (143/100)^2)) /
      (1 + (2 : ℝ) ^ (-243 / 100 : ℝ) +
       (3 : ℝ) ^ (-243 / 100 : ℝ) +
       (4 : ℝ) ^ (-243 / 100 : ℝ) +
       (5 : ℝ) ^ (-243 / 100 : ℝ) +
       (6 : ℝ) ^ (-243 / 100 : ℝ) +
       7 * (7 : ℝ) ^ (-243 / 100 : ℝ) / (143/100))

set_option maxHeartbeats 2000000 in
theorem eulerProductRatioCertificate : eulerComparisonQuotient < 324/1000 := by
  unfold eulerComparisonQuotient
  have p2 := inversePowerEnclosure (x := 2) (lower := 185565/1000000)
    (upper := 185566/1000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have p3 := inversePowerEnclosure (x := 3) (lower := 69278/1000000)
    (upper := 69279/1000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have p4 := inversePowerEnclosure (x := 4) (lower := 34434/1000000)
    (upper := 34435/1000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have p5 := inversePowerEnclosure (x := 5) (lower := 20021/1000000)
    (upper := 20022/1000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have p6 := inversePowerEnclosure (x := 6) (lower := 12855/1000000)
    (upper := 12856/1000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have p7 := inversePowerEnclosure (x := 7) (lower := 8839/1000000)
    (upper := 8840/1000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have l2 := finiteLogUpper (x := 2) (upper := 69315/100000) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have t2 := mul_le_mul l2 p2.2 (by positivity) (by norm_num)
  have l3 := finiteLogUpper (x := 3) (upper := 109862/100000) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have t3 := mul_le_mul l3 p3.2 (by positivity) (by norm_num)
  have l4 := finiteLogUpper (x := 4) (upper := 138630/100000) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have t4 := mul_le_mul l4 p4.2 (by positivity) (by norm_num)
  have l5 := finiteLogUpper (x := 5) (upper := 160944/100000) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have t5 := mul_le_mul l5 p5.2 (by positivity) (by norm_num)
  have l6 := finiteLogUpper (x := 6) (upper := 179176/100000) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have t6 := mul_le_mul l6 p6.2 (by positivity) (by norm_num)
  apply (div_lt_iff₀ (by positivity)).2
  linarith only [p2.1, p3.1, p4.1, p5.1, p6.1, p7.1, p6.2, t2, t3, t4, t5, t6]

/-- Main and pole constants in (ordinary-zero), given the estimates for its
three analytic inputs. The logarithm of the conductor is explicit. -/
theorem ordinaryZeroBound {B logConductor archimedean euler poleIndicator : ℝ}
    (hpole : 0 ≤ poleIndicator)
    (hhadamard : B ≤ (logConductor / 2 + archimedean + euler +
       poleIndicator * (1 / (243 / 100) + 1 / ((243 / 100) - 1))) / (193 / 100))
    (harch : archimedean ≤ -(448 / 1000))
    (heuler : euler ≤ 324 / 1000) :
    B ≤ (50 / 193) * logConductor - 1 / 16 + (3 / 5) * poleIndicator := by
  linarith

/-- From the manuscript's analytic inequalities to (ordinary-zero), with
the numerical evaluations discharged by the preceding exact certificates. -/
theorem ordinaryZeroBoundFromAnalyticInputs {B logConductor archimedean euler poleIndicator : ℝ}
    (hpole : 0 ≤ poleIndicator)
    (hhadamard : B ≤ (logConductor / 2 + archimedean + euler +
       poleIndicator * (1 / (243 / 100) + 1 / ((243 / 100) - 1))) / (193 / 100))
    (harch : archimedean ≤ (1 / 2 : ℝ) * Real.log (343 / 628) - 1 / (2 * (343 / 100)))
    (heuler : euler ≤ eulerComparisonQuotient) :
    B ≤ (50 / 193) * logConductor - 1 / 16 + (3 / 5) * poleIndicator :=
  ordinaryZeroBound hpole hhadamard (harch.trans archimedeanConstant.le)
    (heuler.trans eulerProductRatioCertificate.le)

/-- Summing the pointwise kernel comparison over a zero family with
multiplicity. The input is the scaled real Hadamard identity for that
family, together with the archimedean and Euler-product estimates. -/
theorem ordinaryQuadraticZeroMass {ι : Type*} (zeros : ι → ℂ)
    (critical : ∀ i, (zeros i).re = 1/2)
    {logConductor archimedean euler poleIndicator : ℝ} (hpole : 0 ≤ poleIndicator)
    (hhadamard : HasSum
      (fun i => (100 / 193 : ℝ) * ((((243 / 100 : ℝ) : ℂ) - zeros i)⁻¹).re)
      ((logConductor / 2 + archimedean + euler +
        poleIndicator * (1 / (243 / 100) + 1 / ((243 / 100) - 1))) / (193 / 100)))
    (harch : archimedean ≤ (1 / 2 : ℝ) * Real.log (343 / 628) - 1 / (2 * (343 / 100)))
    (heuler : euler ≤ eulerComparisonQuotient) :
    Summable (fun i => 1 / ‖(zeros i + 1) * (zeros i + 2)‖) ∧
      (∑' i, 1 / ‖(zeros i + 1) * (zeros i + 2)‖) ≤
        (50 / 193) * logConductor - 1 / 16 + (3 / 5) * poleIndicator := by
  have hle := fun i => complexMellinPoissonComparison (critical i)
  have hs := Summable.of_nonneg_of_le (fun i => by positivity) hle hhadamard.summable
  exact ⟨hs, ordinaryZeroBoundFromAnalyticInputs hpole
    (hasSum_le hle hs.hasSum hhadamard) harch heuler⟩

/-- The spacing-factor divisor expansion before specialization to primes.
This also applies to the empty block. -/
theorem spacingProduct {ι : Type*} [DecidableEq ι] (primes : Finset ι)
    (density : ι → ℝ) :
    (∏ p ∈ primes, (1 + density p)) =
      ∑ d ∈ primes.powerset, ∏ p ∈ d, density p := by
  exact Finset.prod_one_add primes

/-- Local diagonal coefficient in the primitive character projector. -/
theorem diagonalCoefficient {prime : ℝ} (hp : 1 < prime) :
    1 - 1 / (prime - 1) = (prime - 2) / (prime - 1) := by
  field_simp [ne_of_gt (sub_pos.mpr hp)]
  ring

theorem spacingCoefficient {prime : ℝ} (hp : 0 < prime) :
    1 + (prime - 3) / prime = 2 - 3 / prime := by
  field_simp [ne_of_gt hp]
  ring

/-- The positive block expansion that yields the spacing coefficient in
the primitive-character mean-square estimate. It applies to every finite
set of positive moduli, and in particular to the distinct primes of u. -/
theorem primitiveSpacingExpansion (primes : Finset ℕ) (hp : ∀ p ∈ primes, 0 < p) :
    (∑ d ∈ primes.powerset, ∏ p ∈ d, ((p : ℝ) - 3) / p) =
      ∏ p ∈ primes, (2 - 3 / (p : ℝ)) := by
  rw [← Finset.prod_one_add]
  exact Finset.prod_congr rfl fun p h => spacingCoefficient (by exact_mod_cast hp p h)


/-- Chebyshev polynomials of the first kind, evaluated by their recurrence. -/
private def chebyshevValue (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n + 2 => 2 * x * chebyshevValue x (n + 1) - chebyshevValue x n

private theorem chebyshevValue_cos (t : ℝ) :
    ∀ n : ℕ, chebyshevValue (Real.cos t) n = Real.cos ((n : ℝ) * t)
  | 0 => by simp [chebyshevValue]
  | 1 => by simp [chebyshevValue]
  | n + 2 => by
    rw [chebyshevValue, chebyshevValue_cos t (n + 1), chebyshevValue_cos t n]
    push_cast
    have hnext : ((n : ℝ) + 2) * t = ((n : ℝ) + 1) * t + t := by ring
    have hprev : (n : ℝ) * t = ((n : ℝ) + 1) * t - t := by ring
    rw [hnext, hprev, Real.cos_add, Real.cos_sub]
    ring

private theorem chebyshevValue_bounded {x : ℝ} (h₀ : -1 ≤ x) (h₁ : x ≤ 1) (n : ℕ) :
    |chebyshevValue x n| ≤ 1 := by
  calc
    |chebyshevValue x n| = |Real.cos ((n : ℝ) * Real.arccos x)| := by
      rw [← chebyshevValue_cos, Real.cos_arccos h₀ h₁]
    _ ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- The degree-seven majorant and radicand printed in §2. -/
def momentP (v : ℝ) : ℝ :=
  (7709 + 5359 * chebyshevValue (2*v-1) 1 - 784 * chebyshevValue (2*v-1) 2 -
   1363 * chebyshevValue (2*v-1) 3 - 431 * chebyshevValue (2*v-1) 4 +
   67 * chebyshevValue (2*v-1) 5 + 107 * chebyshevValue (2*v-1) 6 +
   35 * chebyshevValue (2*v-1) 7) / 10000

def momentQ (v : ℝ) : ℝ :=
  (64 * (1-v)^2 + 9*v^2) * (64 * (1-v)^2 + 25*v^2)

private theorem momentP_nonneg {v : ℝ} (h₀ : 0 ≤ v) (h₁ : v ≤ 1) : 0 ≤ momentP v := by
  have ht : 0 ≤ 1-v := sub_nonneg.mpr h₁
  have heq : 10000 * momentP v =
      2503 * (1-v)^7 + 22845 * v*(1-v)^6 + 82899 * v^2*(1-v)^5 +
      246977 * v^3*(1-v)^4 + 186069 * v^4*(1-v)^3 +
      371959 * v^5*(1-v)^2 + 94289 * v^6*(1-v) + 10699 * v^7 := by
    norm_num [momentP, chebyshevValue]
    ring
  have h : 0 ≤ 10000 * momentP v := by rw [heq]; positivity
  linarith

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem momentCertificateIdentity (v : ℝ) :
    26214400000000 * (momentQ v * (momentP v)^2 / 256 - 1) =
        98641502492 - 1957779900 * chebyshevValue (2 * v - 1) 1
         - 956913960 * chebyshevValue (2 * v - 1) 2
         + 2718017960 * chebyshevValue (2 * v - 1) 3
         + 1372297082 * chebyshevValue (2 * v - 1) 4
         - 2537014952 * chebyshevValue (2 * v - 1) 5
         + 4453381064 * chebyshevValue (2 * v - 1) 6
         - 1348010068 * chebyshevValue (2 * v - 1) 7
         + 4158730774 * chebyshevValue (2 * v - 1) 8
         + 48510629916 * chebyshevValue (2 * v - 1) 9
         + 2880292576 * chebyshevValue (2 * v - 1) 10
         + 3020549456 * chebyshevValue (2 * v - 1) 11
         + 722184710 * chebyshevValue (2 * v - 1) 12
         - 266772048 * chebyshevValue (2 * v - 1) 13
         - 249308146 * chebyshevValue (2 * v - 1) 14
         - 54392992 * chebyshevValue (2 * v - 1) 15
         + 20905326 * chebyshevValue (2 * v - 1) 16
         + 21453460 * chebyshevValue (2 * v - 1) 17
         + 15917650 * chebyshevValue (2 * v - 1) 18 := by
  norm_num [momentP, momentQ, chebyshevValue]
  ring

/-- Uniform strict majorization after the Mellin change of variables,
including both endpoints. -/
theorem quadraticMomentMajorant {v : ℝ} (h₀ : 0 ≤ v) (h₁ : v ≤ 1) :
    16 / Real.sqrt (momentQ v) < momentP v := by
  have bounded (n : ℕ) : |chebyshevValue (2*v-1) n| ≤ 1 :=
    chebyshevValue_bounded (by linarith) (by linarith) n
  have hcert : 0 < 26214400000000 * (momentQ v * (momentP v)^2 / 256 - 1) := by
    rw [momentCertificateIdentity]
    linarith only [(abs_le.mp (bounded 1)).2,
      (abs_le.mp (bounded 2)).2,
      (abs_le.mp (bounded 3)).1,
      (abs_le.mp (bounded 4)).1,
      (abs_le.mp (bounded 5)).2,
      (abs_le.mp (bounded 6)).1,
      (abs_le.mp (bounded 7)).2,
      (abs_le.mp (bounded 8)).1,
      (abs_le.mp (bounded 9)).1,
      (abs_le.mp (bounded 10)).1,
      (abs_le.mp (bounded 11)).1,
      (abs_le.mp (bounded 12)).1,
      (abs_le.mp (bounded 13)).2,
      (abs_le.mp (bounded 14)).2,
      (abs_le.mp (bounded 15)).2,
      (abs_le.mp (bounded 16)).1,
      (abs_le.mp (bounded 17)).1,
      (abs_le.mp (bounded 18)).1]
  have hprod : 256 < momentQ v * (momentP v)^2 := by linarith only [hcert]
  have hq : 0 < momentQ v := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (momentP v))]
  have hs := Real.sq_sqrt hq.le
  have hpos := mul_nonneg (momentP_nonneg h₀ h₁) (Real.sqrt_nonneg (momentQ v))
  apply (div_lt_iff₀ (Real.sqrt_pos.2 hq)).2
  have hsquare : 256 < (momentP v * Real.sqrt (momentQ v)) ^ 2 := by
    rw [mul_pow, hs]
    linarith only [hprod]
  by_contra! hsmall
  have hle := mul_self_le_mul_self hpos hsmall
  nlinarith only [hsquare, hle]


end
end ChenSections.SharedAnalysis

