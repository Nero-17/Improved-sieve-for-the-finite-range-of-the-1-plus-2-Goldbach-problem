import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The switched sieve on the first logarithmic interval, at manuscript commit
`ccdf086`. The elementary majorant, local sieve factor, and final arithmetic
are proved here. The prime-sum and character estimates used in the assembly
appear as explicit hypotheses. -/

namespace ChenSections.LowerSwitch

noncomputable section

open MeasureTheory

def logTruncation (x : ℝ) : ℝ := x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4

/-- The polynomial branch of the weight on the support `0 ≤ x ≤ 1`. -/
def switchedWeight (x : ℝ) : ℝ := x * (1 - x) * (1 - logTruncation x / 43)

/-- The four-term truncation lies below the full positive logarithmic series. -/
theorem logTruncation_le {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    logTruncation x ≤ -Real.log (1-x) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x:=x) (by simpa [abs_of_nonneg hx] using hx1)
  have h₄ := h.summable.sum_le_tsum (Finset.range 4) (fun n _ => by positivity)
  rw [h.tsum_eq] at h₄
  norm_num [Finset.sum_range_succ, logTruncation] at *
  linarith

theorem switchedWeight_majorizes {N x : ℝ} (hN : 0 < N) (hL : Real.log N ≤ 43)
    (hx : 0 ≤ x) (hx1 : x < 1) :
    Real.log (N * (1-x)) * (1-x) * x ≤ Real.log N * switchedWeight x := by
  rw [Real.log_mul hN.ne' (sub_pos.mpr hx1).ne']
  have htr := logTruncation_le hx hx1
  have htr0 : 0 ≤ logTruncation x := by unfold logTruncation; positivity
  have hscaled : Real.log N + Real.log (1-x) ≤ Real.log N * (1 - logTruncation x / 43) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) htr0]
  have h := mul_le_mul_of_nonneg_right hscaled (mul_nonneg (sub_nonneg.mpr hx1.le) hx)
  unfold switchedWeight
  linarith only [h]

theorem switchedWeight_nonneg {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ switchedWeight x := by
  have h2 := pow_le_pow_left₀ hx hx1 2
  have h3 := pow_le_pow_left₀ hx hx1 3
  have h4 := pow_le_pow_left₀ hx hx1 4
  simp only [one_pow] at h2 h3 h4
  apply mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hx1))
  unfold logTruncation
  linarith

/-- The six exponential coefficients of the principal kernel, with `x = exp(-v)`. -/
theorem principalKernel_coefficients (x : ℝ) :
    x * switchedWeight x = x ^ 2 - (44/43) * x ^ 3 + x ^ 4 / 86 +
        x ^ 5 / 258 + x ^ 6 / 516 + x ^ 7 / 172 := by
  unfold switchedWeight logTruncation
  ring

private def kernelTerms : List (ℝ × ℝ) :=
  [(2,1),(3,-44/43),(4,1/86),(5,1/258),(6,1/516),(7,1/172)]

private def exponentialSum : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | (k,c) :: rest, v => c * Real.exp (-k * v) + exponentialSum rest v

private theorem integrate_exponentialSum (terms : List (ℝ × ℝ))
    (hpos : ∀ term ∈ terms, 0 < term.1) :
    IntegrableOn (exponentialSum terms) (Set.Ioi 0) ∧
    (∫ v in Set.Ioi (0 : ℝ), exponentialSum terms v) =
      (terms.map (fun term => term.2 / term.1)).sum := by
  induction terms with
  | nil => simp [exponentialSum]
  | cons term rest ih =>
    obtain ⟨k,c⟩ := term
    have hk : -k < 0 := neg_lt_zero.mpr (hpos (k,c) (by simp))
    obtain ⟨hr, hir⟩ := ih (fun term hm => hpos term (List.mem_cons_of_mem _ hm))
    have ht := (integrableOn_exp_mul_Ioi hk 0).const_mul c
    constructor
    · exact ht.add hr
    · simp only [exponentialSum, List.map_cons, List.sum_cons]
      rw [integral_add ht hr, integral_const_mul, integral_exp_mul_Ioi hk, hir]
      simp
      ring

/-- Exact integral of the kernel in the continuous prime-column comparison.
In particular the integral is strictly smaller than 1/6. -/
theorem principalKernel_integral :
    (∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) * switchedWeight (Real.exp (-v))) =
      2218/13545 := by
  have hexpand (v : ℝ) :
      Real.exp (-v) * switchedWeight (Real.exp (-v)) = exponentialSum kernelTerms v := by
    have hp (n : ℕ) : Real.exp (-v)^n = Real.exp (-(n : ℝ)*v) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [principalKernel_coefficients, hp 2, hp 3, hp 4, hp 5, hp 6, hp 7]
    norm_num [exponentialSum, kernelTerms]
    ring
  have hpos : ∀ term ∈ kernelTerms, 0 < term.1 := by
    intro term ht
    simp [kernelTerms] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  simp_rw [hexpand]
  rw [(integrate_exponentialSum kernelTerms hpos).2]
  norm_num [kernelTerms]

theorem principalKernel_upper {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    x * switchedWeight x ≤ 4/27 := by
  have htr : 0 ≤ logTruncation x := by unfold logTruncation; positivity
  have h := mul_nonneg (mul_nonneg (mul_nonneg hx hx) (sub_nonneg.mpr hx1))
    (div_nonneg htr (by norm_num : (0 : ℝ) ≤ 43))
  have hcube := mul_nonneg (sq_nonneg (x - 2/3)) (show 0 ≤ x + 1/3 by linarith)
  unfold switchedWeight
  nlinarith

/-- All ordinary variables in the two enlarged prime windows still avoid the
small sieve primes by size. Their logarithms are in the plateau before enlargement. -/
theorem long_window_plateau {short long₁ long₂ left : ℝ}
    (hshort : left < short) (hlong₁ : 243/16 < long₁) (hlong₂ : 243/16 < long₂)
    (hproduct : short + long₁ + long₂ < 43) :
    short < 12.625 ∧
    long₁ < 43 - left - 243/16 + 0.1 ∧ long₂ < 43 - left - 243/16 + 0.1 := by
  constructor
  · linarith
  constructor <;> linarith

private def pairDensity : List ℚ → ℚ
  | [] => 0
  | g :: gs => g * gs.sum + pairDensity gs

private def siftedDensity (densities : List ℚ) : ℚ :=
  (densities.map (fun g => 1 - g)).prod

/-- The actual list used only in the partially expanded tail block. -/
def tailDensities : List ℚ :=
  ([11,13,17,19,23,29,31,37,41,43,47,53] : List ℚ).map (fun p => 1 / (p - 1))

def principalFactor (densities : List ℚ) : ℚ :=
  (1 - densities.sum + pairDensity densities) / siftedDensity densities

theorem full_principalFactor : principalFactor tailDensities < 1.028068 := by
  norm_num [principalFactor, tailDensities, pairDensity, siftedDensity]

theorem full_small_product :
    0.1803254 < siftedDensity
      (([3,5,7] : List ℚ).map (fun p => 1 / (p - 1)) ++ tailDensities) := by
  norm_num [siftedDensity, tailDensities]

/-- The constant moment in the first row of the conductor table. At σ=w=0
each complete head prime supplies a factor `2(1-g)`; the final subtraction
removes the trivial conductor. -/
def conductorMassAtZero (head tail : List ℚ) : ℚ :=
  let tailPrincipal := 1 - tail.sum + pairDensity tail
  let singles := (tail.map (fun g => (1 - tail.sum + g) * (1-g))).sum
  let pairs := pairDensity (tail.map (fun g => 1-g))
  (head.map (fun g => 2*(1-g))).prod * (tailPrincipal + singles + pairs) -
    siftedDensity head * tailPrincipal

theorem full_conductorMassAtZero :
    conductorMassAtZero (([3,5,7] : List ℚ).map (fun p => 1/(p-1))) tailDensities <
    166.575 := by
  norm_num [conductorMassAtZero, tailDensities, pairDensity, siftedDensity]

theorem principalFactor_adjoin (g : ℚ) (densities : List ℚ)
    (hg : g ≠ 1) (hprod : siftedDensity densities ≠ 0) :
    principalFactor (g :: densities) - principalFactor densities =
      g * pairDensity densities / ((1-g) * siftedDensity densities) := by
  have hg' : 1 - g ≠ 0 := sub_ne_zero.mpr (Ne.symm hg)
  simp only [principalFactor, List.sum_cons, pairDensity]
  change _ / ((1 - g) * siftedDensity densities) - _ / siftedDensity densities = _
  field_simp
  ring

/-- A one-prime deletion on the nonprincipal coefficient pairs. By iterating it,
conductors containing a removed prime can be paired with the remaining ones. -/
theorem conductor_deletion {density coefficient₁ coefficient₂ cost₁ cost₂ : ℝ}
    (hd : 0 ≤ density) (hc : 0 ≤ cost₁) (hd1 : density ≤ 1)
    (hcost : density * cost₁ ≤ cost₂) :
    density * cost₁ * |coefficient₁ - coefficient₂| ≤
      cost₁ * |coefficient₁| + cost₂ * |coefficient₂| := by
  calc
    _ ≤ density * cost₁ * (|coefficient₁| + |coefficient₂|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (mul_nonneg hd hc)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hc hd1) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hcost (abs_nonneg _))

/-- The moments after expanding the pointwise character estimate and integrating. -/
def majorantFromMoments (c d moment₀ moment₁ moment₂ : ℝ) : ℝ :=
  (0.255*c^2 + 1.022*c*d + 1.15*d^2)*moment₀ +
    (2*d*(0.255*c+0.511*d))*moment₁ + (0.255*d^2)*moment₂

def pieceBudget (c d shortMass shortSpacing : ℝ) : ℝ :=
  shortMass * majorantFromMoments c d 166.575 1433.487 12916.281 +
  shortSpacing * majorantFromMoments c d 11.3860 80.7824 637.8431

/-- The tenth Taylor partial sum at 21.415/16, followed by a power,
gives a rational certificate for the shared normalization. -/
theorem first_normalization :
    6*42.83*Real.exp (-42.83/2) / (4*0.18032) ≤ 0.0000001786 := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ (21.415/16 : ℝ) by norm_num) 10
  have hsmall : (3.813 : ℝ) ≤ Real.exp (21.415/16) := by
    apply le_trans _ h
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hlarge := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.813 by norm_num) hsmall 16
  rw [← Real.exp_nat_mul] at hlarge
  norm_num at hlarge
  rw [show (-42.83/2 : ℝ) = -(21.415) by norm_num, Real.exp_neg]
  field_simp
  nlinarith

theorem small_prime_endpoint :
    6*43*Real.exp (2*4.0625-2*42.83) / 0.18032 < 3.1/10^31 := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ (77.535/64 : ℝ) by norm_num) 10
  have hsmall : (3.3584 : ℝ) ≤ Real.exp (77.535/64) := by
    apply le_trans _ h
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hlarge := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.3584 by norm_num) hsmall 64
  rw [← Real.exp_nat_mul] at hlarge
  norm_num at hlarge
  rw [show (2*4.0625-2*42.83 : ℝ) = -(77.535) by norm_num, Real.exp_neg]
  field_simp
  nlinarith

theorem character_piece_budgets {normalization : ℝ}
    (hn : normalization ≤ 0.0000001786) :
    normalization * pieceBudget 1.60 0.80 0.94 60 < 0.00332 ∧
    normalization * pieceBudget 1.21 0.55 0.60 229 < 0.00504 := by
  norm_num [pieceBudget, majorantFromMoments] at *
  constructor <;> linarith

/-- Rounding the three separate prime-sum estimates outward. -/
theorem switched_principal_brackets {sharp columnError rampError : ℝ}
    (hs : sharp < 0.16261851) (hc : columnError ≤ 0.00109390)
    (hr : rampError ≤ 0.00536802) :
    sharp + columnError < 0.163713 ∧ sharp + columnError + rampError < 0.169081 := by
  constructor <;> linarith

/-- Rational Taylor certificates used in the bounds for both prime columns. -/
private theorem exp_lower_by_eighths {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hseries : b ≤ ∑ i ∈ Finset.range 16, (x/8)^i / (i.factorial : ℝ)) :
    b^8 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ x/8 by positivity) 16
  have hp := pow_le_pow_left₀ hb (le_trans hseries h) 8
  rwa [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * (x/8) = x by push_cast; ring] at hp

private theorem lower_cutoff_exponential :
    Real.exp (-15.0875/2) ≤ 0.00052940862 := by
  have h := exp_lower_by_eighths (x:=7.54375) (b:=2.5675926555) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [show (-15.0875/2 : ℝ) = -(7.54375) by norm_num, Real.exp_neg, ← one_div]
  exact le_trans (one_div_le_one_div_of_le (by positivity) h) (by norm_num)

private theorem upper_cutoff_exponential :
    Real.exp (-12.825/2) ≤ 0.00164091709 := by
  have h := exp_lower_by_eighths (x:=6.4125) (b:=2.22902105433) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [show (-12.825/2 : ℝ) = -(6.4125) by norm_num, Real.exp_neg, ← one_div]
  exact le_trans (one_div_le_one_div_of_le (by positivity) h) (by norm_num)

/-- The lower-endpoint reciprocal-prime computation uses the complete finite
prime set up to 53 and the stated upper bound for the Meissel–Mertens constant. -/
theorem first_prime_endpoint_mertens {B : ℝ} (hB : B ≤ 0.26157) :
    0.01714 < (∑ p ∈ (Finset.Icc 2 53).filter Nat.Prime, 1/(p:ℝ)) -
      Real.log 4.0625 - B := by
  have hp : (Finset.Icc 2 53).filter Nat.Prime =
      {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53} := by decide
  have he := exp_lower_by_eighths (x:=1.4018) (b:=1.1915142771) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hl : Real.log 4.0625 ≤ 1.4018 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr (le_trans (by norm_num) he)
  rw [hp]
  norm_num
  linarith

theorem prime_column_masses :
    Real.log ((43-4.0625-15.0875)/15.0875) +
        2*(3*15.0875*Real.exp (-15.0875/2)/25) ≤ 0.4598347 ∧
    Real.log (12.825/4.0625) + 3*12.825*Real.exp (-12.825/2)/25 - 0.01544 ≤
        1.1366833 := by
  have hi := exp_lower_by_eighths (x:=0.45791764) (b:=1.0589096059) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have ho := exp_lower_by_eighths (x:=1.14959785) (b:=1.15453738497) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hli : Real.log ((43-4.0625-15.0875)/15.0875) ≤ 0.45791764 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr (le_trans (by norm_num) hi)
  have hlo : Real.log (12.825/4.0625) ≤ 1.14959785 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr (le_trans (by norm_num) ho)
  constructor
  · linarith [lower_cutoff_exponential]
  · linarith [upper_cutoff_exponential]

/-- The boundary coefficient and the errors involving the six kernel
coefficients in the twice-integrated prime-column estimate. -/
def derivativeErrorFactor (T : ℝ) : ℝ :=
  1 + 4/(27*T) +
    (([(2,1),(3,44/43),(4,1/86),(5,1/258),(6,1/516),(7,1/172)] : List (ℝ × ℝ)).map
      (fun (k,c) => c*(k-1 + ((k-1)*(k-2) + |3-2*k|/T + 2/T^2)/(k-1/2)))).sum

theorem prime_column_errors :
    15.0875*Real.exp (-15.0875/2)/25 ≤ 0.00031949811 ∧
    0.047*Real.exp (-15.0875/2)/15.0875*derivativeErrorFactor 15.0875 ≤
      0.0000085287800 := by
  norm_num [derivativeErrorFactor]
  constructor <;> linarith [lower_cutoff_exponential]

/-- Combining the two boundary contributions, simultaneous boundary, and
constant errors, and separately averaging the two lower ramps. -/
theorem prime_column_rounding :
    3*43/2 * 1.1366833 *
      (2*0.00031949811/(6*15.0875) + 0.00031949811^2*(4/27) +
        0.0000085287800*(2*0.4598347+0.00031949811)) < (0.00109390 : ℝ) ∧
    3*43/2 * 1.1366833 * 0.1/(6*15.0875^2) < (0.00536802 : ℝ) := by
  norm_num

theorem sharp_outer_sum {chord error endpointWeight : ℝ}
    (hchord : chord ≤ 0.16092312) (herror : error ≤ 0.00520405)
    (hweight : 0.227245181 ≤ endpointWeight) :
    chord + error - 0.01544*endpointWeight < 0.16261851 := by
  linarith

/-- The final numerical implication of Proposition `first-paper` in units X V_N(z).
The first hypothesis is the ordinary-sieve estimate, and the charge hypotheses
correspond to the principal, two nonprincipal, and small-endpoint estimates. -/
theorem first_cell_margin
    {ordinary principal firstCharacter secondCharacter endpoint weightedSum : ℝ}
    (hordinary : 0.19019 < ordinary)
    (hprincipal : principal ≤ 0.169081 * 1.028068)
    (hfirst : firstCharacter ≤ 0.00332) (hsecond : secondCharacter ≤ 0.00504)
    (hendpoint : endpoint ≤ 3.1 / 10^31)
    (hsieve : ordinary - principal - firstCharacter - secondCharacter - endpoint ≤ weightedSum) :
    0.008 < weightedSum := by
  linarith

end

end ChenSections.LowerSwitch
