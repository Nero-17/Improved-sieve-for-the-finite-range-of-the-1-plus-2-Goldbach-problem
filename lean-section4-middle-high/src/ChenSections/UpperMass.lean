import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Section 3, “Main masses of the sieve weights”.

The list of sieve primes is supplied in decreasing order. The pruning test
receives the previously selected primes, most recent first, and the candidate
prime. With the test in the manuscript, the two coordinates below give the
upper and lower Rosser masses at a fixed realization of the labels. -/

namespace ChenSections.UpperMass

noncomputable section

open MeasureTheory
open scoped ENNReal

def sieveProduct {α : Type*} (g : α → ℝ) : List α → ℝ
  | [] => 1
  | p :: ps => (1 - g p) * sieveProduct g ps

/-- Skipping a prime retains the same parity. Including it reverses parity
and introduces a factor of `-g p`. The upper state tests the next inclusion. -/
def rosserMass {α : Type*} (g : α → ℝ) (passes : List α → α → Bool) :
    List α → List α → ℝ × ℝ
  | [], _ => (1, 1)
  | p :: ps, selected =>
    let skip := rosserMass g passes ps selected
    let take := rosserMass g passes ps (p :: selected)
    (skip.1 - (if passes selected p then g p * take.2 else 0),
      skip.2 - g p * take.1)

/-- Each first rejection charges the entire unpruned product on the remaining
primes. The coordinates collect first rejections at odd and even depth. -/
def rejectedMass {α : Type*} (g : α → ℝ) (passes : List α → α → Bool) :
    List α → List α → ℝ × ℝ
  | [], _ => (0, 0)
  | p :: ps, selected =>
    let skip := rejectedMass g passes ps selected
    let take := rejectedMass g passes ps (p :: selected)
    (skip.1 + (if passes selected p then g p * take.2 else g p * sieveProduct g ps),
      skip.2 + g p * take.1)

theorem firstRejectionDecomposition {α : Type*} (g : α → ℝ)
    (passes : List α → α → Bool) (ps : List α) (selected : List α) :
    (rosserMass g passes ps selected).1 - sieveProduct g ps =
        (rejectedMass g passes ps selected).1 ∧
      sieveProduct g ps - (rosserMass g passes ps selected).2 =
        (rejectedMass g passes ps selected).2 := by
  induction ps generalizing selected with
  | nil => simp [rosserMass, sieveProduct, rejectedMass]
  | cons p ps ih =>
    obtain ⟨upperSkip, lowerSkip⟩ := ih selected
    obtain ⟨upperTake, lowerTake⟩ := ih (p :: selected)
    cases test : passes selected p <;>
      simp [rosserMass, sieveProduct, rejectedMass, test, ← upperSkip, ← lowerSkip,
        ← upperTake, ← lowerTake] <;>
      constructor <;> ring

theorem sieveProduct_nonneg {α : Type*} (g : α → ℝ) (hg : ∀ p, g p ≤ 1)
    (ps : List α) : 0 ≤ sieveProduct g ps := by
  induction ps with
  | nil => simp [sieveProduct]
  | cons p ps ih => exact mul_nonneg (sub_nonneg.mpr (hg p)) ih

theorem rejectedMass_nonneg {α : Type*} (g : α → ℝ)
    (hg : ∀ p, 0 ≤ g p) (hg' : ∀ p, g p ≤ 1)
    (passes : List α → α → Bool) (ps selected : List α) :
    0 ≤ (rejectedMass g passes ps selected).1 ∧ 0 ≤ (rejectedMass g passes ps selected).2 := by
  induction ps generalizing selected with
  | nil => simp [rejectedMass]
  | cons p ps ih =>
    obtain ⟨upperSkip, lowerSkip⟩ := ih selected
    obtain ⟨upperTake, lowerTake⟩ := ih (p :: selected)
    constructor
    · apply add_nonneg upperSkip
      split
      · exact mul_nonneg (hg p) lowerTake
      · exact mul_nonneg (hg p) (sieveProduct_nonneg g hg' ps)
    · exact add_nonneg lowerSkip (mul_nonneg (hg p) upperTake)

/-- Multiplicative densities give mass bounds. Taking `g` to be the
divisibility indicators gives the same inequalities for individual integers. -/
theorem rosserSandwich {α : Type*} (g : α → ℝ)
    (hg : ∀ p, 0 ≤ g p) (hg' : ∀ p, g p ≤ 1)
    (passes : List α → α → Bool) (ps selected : List α) :
    (rosserMass g passes ps selected).2 ≤ sieveProduct g ps ∧
      sieveProduct g ps ≤ (rosserMass g passes ps selected).1 := by
  obtain ⟨upper, lower⟩ := firstRejectionDecomposition g passes ps selected
  obtain ⟨hupper, hlower⟩ := rejectedMass_nonneg g hg hg' passes ps selected
  exact ⟨sub_nonneg.mp (hlower.trans lower.ge), sub_nonneg.mp (hupper.trans upper.ge)⟩

theorem inverseSquareIntegral {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∫ x in u..v, (x ^ 2)⁻¹) = u⁻¹ - v⁻¹ := by
  have hn : (0 : ℝ) ∉ Set.uIcc u v := fun h => (not_le.mpr (lt_min hu hv)) h.1
  have h := integral_zpow (n := (-2 : ℤ)) (a := u) (b := v) (Or.inr ⟨by norm_num, hn⟩)
  norm_num at h
  linarith

/-- Normalization of the independent density attached to each prime. -/
theorem primeLabelDensityIntegral {J g : ℝ} (hJ : 0 < J) (hg : 0 < g) (hg' : g < 1) :
    (∫ τ in J..J / (1 - g), (J / g) * (τ ^ 2)⁻¹) = 1 := by
  rw [intervalIntegral.integral_const_mul, inverseSquareIntegral hJ (div_pos hJ (sub_pos.mpr hg'))]
  field_simp [ne_of_gt hJ, ne_of_gt hg, ne_of_gt (sub_pos.mpr hg')]
  ring

theorem primeLabelDensityBound {J g τ : ℝ} (hg : 0 < g) (hτ : 0 < τ) (hJτ : J ≤ τ) :
    g * ((J / g) * (τ ^ 2)⁻¹) ≤ τ⁻¹ := by
  have hcancel : g * ((J / g) * (τ ^ 2)⁻¹) = J / τ ^ 2 := by
    field_simp [hg.ne', hτ.ne']
  rw [hcancel, ← one_div]
  apply (div_le_div_iff₀ (sq_pos_of_pos hτ) hτ).mpr
  nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr hJτ)]

/-- Rescaled singleton first rejection, including the empty region for `s ≥ 3`. -/
theorem singletonRejectionIntegral {s : ℝ} (hs : 0 < s) :
    (∫ v in min (s / 3) 1..1, (v ^ 2)⁻¹) = max (3 / s - 1) 0 := by
  rw [inverseSquareIntegral (lt_min (by linarith) zero_lt_one) zero_lt_one, inv_one]
  by_cases h : s ≤ 3
  · rw [min_eq_left (by linarith), max_eq_left (sub_nonneg.mpr ((le_div_iff₀ hs).mpr (by linarith)))]
    field_simp
  · rw [min_eq_right (by linarith), max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hs).mpr (by linarith)))]
    norm_num

/-- The classical delay equation for `w * F w` on `w > 3` and its
initial condition give the upper integral bound at every finite endpoint. -/
theorem finiteUpperDelayBound {s B : ℝ} (hs : 1 ≤ s) (hB : max s 3 ≤ B)
    (F f : ℝ → ℝ) (hboundary : 1 ≤ F B)
    (hseed : s ≤ 3 → s * F s = 3 * F 3)
    (hcont : ContinuousOn (fun w => w * F w) (Set.Icc (max s 3) B))
    (hderiv : ∀ w ∈ Set.Ioo (max s 3) B,
      HasDerivAt (fun t => t * F t) (f (w - 1)) w)
    (hint : IntervalIntegrable (fun w => f (w - 1)) volume (max s 3) B) :
    s * max (3 / s - 1) 0 + (∫ w in max s 3..B, (1 - f (w - 1))) ≤ s * (F s - 1) := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hB hcont hderiv hint
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint, intervalIntegral.integral_const,
    smul_eq_mul, mul_one, hFTC]
  have hBpos : 0 ≤ B := by linarith [(le_max_right s 3).trans hB]
  have hBterm := mul_nonneg hBpos (sub_nonneg.mpr hboundary)
  have hspos : 0 < s := by linarith
  by_cases h : s ≤ 3
  · have hscaled : s * (3 / s - 1) = 3 - s := by field_simp
    rw [max_eq_left (sub_nonneg.mpr ((le_div_iff₀ hspos).mpr (by linarith))),
      hscaled, max_eq_right h]
    nlinarith [hseed h]
  · rw [max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hspos).mpr (by linarith))),
      max_eq_left (le_of_not_ge h)]
    nlinarith

/-- The other delay equation starts at 2. Differentiability is imposed only
on the open interval, allowing a corner at the initial threshold. -/
theorem finiteLowerDelayBound {s B : ℝ} (hs : 2 ≤ s) (hB : s ≤ B)
    (F f : ℝ → ℝ) (hboundary : f B ≤ 1)
    (hcont : ContinuousOn (fun w => w * f w) (Set.Icc s B))
    (hderiv : ∀ w ∈ Set.Ioo s B, HasDerivAt (fun t => t * f t) (F (w - 1)) w)
    (hint : IntervalIntegrable (fun w => F (w - 1)) volume s B) :
    (∫ w in s..B, (F (w - 1) - 1)) ≤ s * (1 - f s) := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hB hcont hderiv hint
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, mul_one, hFTC]
  have hBpos : 0 ≤ B := by linarith
  nlinarith [mul_nonneg hBpos (sub_nonneg.mpr hboundary)]

abbrev UpperDomain := {s : ℝ // 1 ≤ s}
abbrev LowerDomain := {s : ℝ // 2 ≤ s}

/-- After fixing the first label, an odd-depth rejection can occur only above
`max s 3`. The remaining even problem has threshold `w - 1 ≥ 2`. -/
def upperDelay (f : LowerDomain → ℝ≥0∞) (s : UpperDomain) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (s : ℝ)) * ∫⁻ w : ℝ,
    if h : max (s : ℝ) 3 ≤ w then
      f ⟨w - 1, by have := (le_max_right (s : ℝ) 3).trans h; linarith⟩ else 0

/-- An even-depth rejection has no test on the first selected label. -/
def lowerDelay (f : UpperDomain → ℝ≥0∞) (s : LowerDomain) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (s : ℝ)) * ∫⁻ w : ℝ,
    if h : (s : ℝ) ≤ w then f ⟨w - 1, by have := s.property.trans h; linarith⟩ else 0

theorem upperDelay_mono : Monotone upperDelay := by
  intro f g h s
  unfold upperDelay
  apply mul_le_mul_of_nonneg_left ?_ zero_le
  apply lintegral_mono
  intro w
  by_cases hw : max (s : ℝ) 3 ≤ w
  · simp only [hw, dite_true]
    apply h
  · simp [hw]

theorem lowerDelay_mono : Monotone lowerDelay := by
  intro f g h s
  unfold lowerDelay
  apply mul_le_mul_of_nonneg_left ?_ zero_le
  apply lintegral_mono
  intro w
  by_cases hw : (s : ℝ) ≤ w
  · simp only [hw, dite_true]
    apply h
  · simp [hw]

def singletonGap (s : UpperDomain) : ℝ≥0∞ :=
  ENNReal.ofReal (max (3 / (s : ℝ) - 1) 0)

/-- The finite recursion from the two delay integral formulas, truncated at
the specified depth. The two coordinates start at odd and even parity. -/
def parityTruncation : ℕ → (UpperDomain → ℝ≥0∞) × (LowerDomain → ℝ≥0∞)
  | 0 => (0, 0)
  | n + 1 =>
    (fun s => singletonGap s + upperDelay (parityTruncation n).2 s,
     fun s => lowerDelay (parityTruncation n).1 s)

/-- For the classical envelopes use `upperBound = F - 1` and
`lowerBound = 1 - f`, in extended nonnegative reals. The two explicit
inequalities are the integrated delay-equation inputs. -/
theorem parityTruncation_le (upperBound : UpperDomain → ℝ≥0∞)
    (lowerBound : LowerDomain → ℝ≥0∞)
    (hupper : ∀ s, singletonGap s + upperDelay lowerBound s ≤ upperBound s)
    (hlower : ∀ s, lowerDelay upperBound s ≤ lowerBound s) (n : ℕ) :
    (parityTruncation n).1 ≤ upperBound ∧ (parityTruncation n).2 ≤ lowerBound := by
  induction n with
  | zero => exact ⟨fun _ => zero_le, fun _ => zero_le⟩
  | succ n ih =>
    exact ⟨fun s => (add_le_add le_rfl (upperDelay_mono ih.2 s)).trans (hupper s),
      fun s => (lowerDelay_mono ih.1 s).trans (hlower s)⟩

end

end ChenSections.UpperMass
