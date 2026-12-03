import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Direct interval certificates for the two logarithmic integrals in §3.
The linear bounds on each of the 24 cells have cubic products, whose
integrals are evaluated exactly. All tabulation is rational. -/
namespace ChenSections.UpperQuadrature

open Real Finset intervalIntegral

def height : ℚ := 613/445
def node (i : ℕ) : ℚ := i*height/24

private def logPolynomial (q : ℚ) : ℚ :=
  2 * ∑ i ∈ range 8, ((q-1)/(q+1))^(2*i+1)/(2*i+1)

private def logLower (q : ℚ) : ℚ := ⌊1000000 * logPolynomial q⌋ / 1000000
private def logUpper (q : ℚ) : ℚ := logLower q + 2/1000000

private theorem log_enclosure (q : ℚ) (h₁ : 1 ≤ q) (h₂ : q ≤ 2.4) :
    (logLower q : ℝ) ≤ log q ∧ log q ≤ (logUpper q : ℝ) := by
  let x : ℝ := ((q:ℝ)-1)/(q+1)
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast h₁
  have hq₂' : (q:ℝ) ≤ ((2.4:ℚ):ℝ) := Rat.cast_le.mpr h₂
  norm_num at hq₂'
  have hden : 0 < (q:ℝ)+1 := by linarith
  have hx : 0 ≤ x := div_nonneg (by linarith) hden.le
  have hx₂ : x ≤ 7/17 := (div_le_iff₀ hden).2 (by linarith)
  have hid : (1+x)/(1-x) = (q:ℝ) := by dsimp [x]; field_simp; ring
  have hl := Real.sum_range_le_log_div hx (by linarith : x < 1) 8
  have hu := Real.log_div_le_sum_range_add hx (by linarith : x < 1) 8
  rw [hid] at hl hu
  have htail : x^17/(1-x^2) ≤ (7/17)^17/(1-(7/17:ℝ)^2) := by
    gcongr
  have heq : (logPolynomial q : ℝ) =
      2 * ∑ i ∈ range 8, x^(2*i+1)/(2*i+1) := by
    unfold logPolynomial x; push_cast; rfl
  have hfloor₁ : (logLower q) ≤ logPolynomial q := by
    unfold logLower
    have h := Int.floor_le (1000000 * logPolynomial q)
    linarith
  have hfloor₂ : logPolynomial q < logLower q + 1/1000000 := by
    unfold logLower
    have h := Int.lt_floor_add_one (1000000*logPolynomial q)
    linarith
  have hlr : (logLower q : ℝ) ≤ (logPolynomial q : ℝ) := by exact_mod_cast hfloor₁
  have hur : (logPolynomial q : ℝ) < ((logLower q + 1/1000000 : ℚ):ℝ) :=
    Rat.cast_lt.mpr hfloor₂
  push_cast at hur
  rw [heq] at hlr hur
  norm_num at htail
  change _ ∧ _ ≤ ((logLower q + 2/1000000 : ℚ) : ℝ)
  push_cast
  constructor <;> linarith

private def lowerCubic (l r x : ℚ) : ℚ :=
  (logLower (1+l) + (x-l)/(1+r)) *
  (1/(2+l) - (x-l)/(2+l)^2) *
  (logLower ((3+height)/(3+r)) + (r-x)/(3+r))

private def upperCubic (l r x : ℚ) : ℚ :=
  (logUpper (1+l) + (x-l)/(1+l)) *
  (1/(2+l) - (x-l)/((2+l)*(2+r))) *
  (logUpper ((3+height)/(3+r)) + (r-x)/(3+l) +
    logUpper (1+height-r) + (r-x)/(1+height-r))

private def cellMass (f : ℚ → ℚ → ℚ → ℚ) (i : ℕ) : ℚ :=
  let l := node i
  let r := node (i+1)
  (r-l)/6 * (f l r l + 4*f l r ((l+r)/2) + f l r r)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
/-- All arithmetic is evaluated by the Lean kernel. -/
theorem rational_grid_margins :
    (0.0320 : ℚ) < ∑ i ∈ range 24, cellMass lowerCubic i ∧
    (∑ i ∈ range 24, cellMass upperCubic i) < (0.1292 : ℚ) := by
  decide +kernel

/-- Integration of a product of three affine functions is exact at the two
endpoints and the midpoint with Simpson weights. -/
private theorem cubic_integral (l r a b c d e f : ℝ) :
    (∫ x in l..r, (a*x+b)*(c*x+d)*(e*x+f)) =
      (r-l)/6 * ((a*l+b)*(c*l+d)*(e*l+f) +
        4*((a*((l+r)/2)+b)*(c*((l+r)/2)+d)*(e*((l+r)/2)+f)) +
        (a*r+b)*(c*r+d)*(e*r+f)) := by
  let P (x : ℝ) := a*c*e/4*x^4 + (a*c*f+a*d*e+b*c*e)/3*x^3 +
    (a*d*f+b*c*f+b*d*e)/2*x^2 + b*d*f*x
  have derivP (x : ℝ) : HasDerivAt P ((a*x+b)*(c*x+d)*(e*x+f)) x := by
    unfold P
    convert (((((hasDerivAt_pow 4 x).const_mul (a*c*e/4)).add
       ((hasDerivAt_pow 3 x).const_mul ((a*c*f+a*d*e+b*c*e)/3))).add
       ((hasDerivAt_pow 2 x).const_mul ((a*d*f+b*c*f+b*d*e)/2))).add
       ((hasDerivAt_id x).const_mul (b*d*f))) using 1 <;> first | rfl | ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => derivP x)
    (show IntervalIntegrable _ _ l r from (by fun_prop : Continuous _).intervalIntegrable _ _)]
  unfold P
  ring


private theorem logLower_nonneg (q : ℚ) (hq : 1 ≤ q) : 0 ≤ logLower q := by
  have hx : 0 ≤ (q-1)/(q+1) := div_nonneg (by linarith) (by linarith)
  have hp : 0 ≤ logPolynomial q := by
    unfold logPolynomial
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg (fun i _ => by positivity)
  have hf : 0 ≤ ⌊1000000*logPolynomial q⌋ := Int.floor_nonneg.mpr (by positivity)
  unfold logLower
  positivity

/-- Endpoint differences of the logarithm are between the endpoint slopes
multiplied by the interval length. -/
private theorem log_difference {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (v-u)/v ≤ log v - log u ∧ log v - log u ≤ (v-u)/u := by
  have hv := hu.trans_le huv
  have a := Real.log_le_sub_one_of_pos (div_pos hu hv)
  have b := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [log_div hu.ne' hv.ne'] at a
  rw [log_div hv.ne' hu.ne'] at b
  rw [sub_div, sub_div, div_self hv.ne', div_self hu.ne']
  constructor <;> linarith

noncomputable def integrand (j x : ℝ) : ℝ :=
  log (1+x) * (1/(2+x)) *
    (log ((3+(height:ℝ))/(3+x)) + j*log (1+(height:ℝ)-x))

private noncomputable def lowerCurve (l r : ℚ) (x : ℝ) : ℝ :=
  ((logLower (1+l):ℝ) + (x-l)/(1+r)) *
  (1/(2+l) - (x-l)/(2+l)^2) *
  ((logLower ((3+height)/(3+r)):ℝ) + (r-x)/(3+r))

private noncomputable def upperCurve (l r : ℚ) (x : ℝ) : ℝ :=
  ((logUpper (1+l):ℝ) + (x-l)/(1+l)) *
  (1/(2+l) - (x-l)/((2+l)*(2+r))) *
  ((logUpper ((3+height)/(3+r)):ℝ) + (r-x)/(3+l) +
    (logUpper (1+height-r):ℝ) + (r-x)/(1+(height:ℝ)-r))

private theorem lowerCurve_at (l r x : ℚ) :
    lowerCurve l r x = ((lowerCubic l r x):ℝ) := by
  unfold lowerCurve lowerCubic; push_cast; rfl

private theorem upperCurve_at (l r x : ℚ) :
    upperCurve l r x = ((upperCubic l r x):ℝ) := by
  unfold upperCurve upperCubic; push_cast; rfl

private theorem local_envelope (l r : ℚ) (hl : 0 ≤ l) (hr : r ≤ height)
    {x : ℝ} (hlx : (l:ℝ) ≤ x) (hxr : x ≤ (r:ℝ)) :
    lowerCurve l r x ≤ integrand 0 x ∧ integrand 1 x ≤ upperCurve l r x := by
  have hl' : 0 ≤ (l:ℝ) := by exact_mod_cast hl
  have hlr' := hlx.trans hxr
  have hlr : l ≤ r := by exact_mod_cast hlr'
  have hr' : (r:ℝ) ≤ (height:ℝ) := Rat.cast_le.mpr hr
  have hh : (height:ℝ) < 1.4 := by norm_num [height]
  have hx : 0 ≤ x := hl'.trans hlx
  have h1 := log_enclosure (1+l) (by linarith) (by unfold height at hr; linarith)
  have h2q : 1 ≤ (3+height)/(3+r) := (le_div_iff₀ (by linarith)).2 (by linarith)
  have h2 := log_enclosure _ h2q (by
    apply (div_le_iff₀ (by linarith)).2; unfold height; linarith)
  have h3 := log_enclosure (1+height-r) (by linarith) (by unfold height; linarith)
  push_cast at h1 h2 h3
  have hxlog := log_difference (u := 1+(l:ℝ)) (v := 1+x) (by linarith) (by linarith)
  have hrlog := log_difference (u := 3+x) (v := 3+(r:ℝ)) (by linarith) (by linarith)
  have htlog := log_difference (u := 1+(height:ℝ)-r) (v := 1+(height:ℝ)-x)
    (by linarith) (by linarith)
  have hL : (x-l)/(1+r) ≤ (x-l)/(1+x) := by gcongr
  have hM : (r-x)/(3+x) ≤ (r-x)/(3+l) := by gcongr
  have hrlogEq : log ((3+(height:ℝ))/(3+x)) =
      log ((3+(height:ℝ))/(3+r)) + log (3+(r:ℝ)) - log (3+x) := by
    rw [log_div (by linarith) (by linarith), log_div (by linarith) (by linarith)]
    ring
  have hxlog' : ((logLower (1+l):ℝ) + (x-l)/(1+r) ≤ log (1+x)) ∧
      (log (1+x) ≤ (logUpper (1+l):ℝ) + (x-l)/(1+l)) := by
    ring_nf at hxlog ⊢ hL
    constructor <;> linarith [h1.1, h1.2, hxlog.1, hxlog.2]
  have hrlog' : ((logLower ((3+height)/(3+r)):ℝ) + (r-x)/(3+r) ≤
        log ((3+(height:ℝ))/(3+x))) ∧
      (log ((3+(height:ℝ))/(3+x)) ≤ (logUpper ((3+height)/(3+r)):ℝ) + (r-x)/(3+l)) := by
    rw [hrlogEq]
    rw [show 3+(r:ℝ)-(3+x) = r-x by ring] at hrlog
    constructor <;> linarith [h2.1, h2.2, hrlog.1, hrlog.2]
  have htlog' : log (1+(height:ℝ)-x) ≤
      (logUpper (1+height-r):ℝ) + (r-x)/(1+(height:ℝ)-r) := by
    rw [show 1+(height:ℝ)-x-(1+height-r) = r-x by ring] at htlog
    linarith [h3.2, htlog.2]
  have hinv : 1/(2+x) = 1/(2+(l:ℝ)) - (x-l)/((2+l)*(2+x)) := by
    field_simp; ring
  have hLb : (x-l)/((2+(l:ℝ))*(2+x)) ≤ (x-l)/(2+l)^2 := by
    rw [sq]; gcongr
  have hUb : (x-l)/((2+(l:ℝ))*(2+r)) ≤ (x-l)/((2+l)*(2+x)) := by gcongr
  have hposL₁ : 0 ≤ (logLower (1+l):ℝ) + (x-l)/(1+r) := by
    have ha : 0 ≤ (logLower (1+l):ℝ) := Rat.cast_nonneg.mpr (logLower_nonneg _ (by linarith))
    exact add_nonneg ha (div_nonneg (by linarith) (by linarith))
  have hposL₂ : 0 ≤ 1/(2+(l:ℝ)) - (x-l)/(2+l)^2 := by
    apply sub_nonneg.mpr; apply (div_le_iff₀ (by positivity)).2
    rw [sq, ← mul_assoc, one_div_mul_cancel (by positivity : (2+(l:ℝ)) ≠ 0), one_mul]
    linarith
  have hposL₃ : 0 ≤ (logLower ((3+height)/(3+r)):ℝ) + (r-x)/(3+r) := by
    have ha : 0 ≤ (logLower ((3+height)/(3+r)):ℝ) := Rat.cast_nonneg.mpr (logLower_nonneg _ h2q)
    exact add_nonneg ha (div_nonneg (by linarith) (by linarith))
  have hposLog₁ := hposL₁.trans hxlog'.1
  have hposLog₃ := hposL₃.trans hrlog'.1
  have hposLog₄ : 0 ≤ log (1+(height:ℝ)-x) := log_nonneg (by linarith)
  unfold lowerCurve upperCurve integrand
  simp only [zero_mul, add_zero, one_mul]
  constructor
  · have ha := mul_le_mul hxlog'.1 (by linarith [hinv,hLb] :
          1/(2+(l:ℝ)) - (x-l)/(2+l)^2 ≤ 1/(2+x)) hposL₂ hposLog₁
    exact mul_le_mul ha hrlog'.1 hposL₃ (mul_nonneg hposLog₁ (by positivity))
  · have hb : 1/(2+x) ≤ 1/(2+(l:ℝ)) - (x-l)/((2+l)*(2+r)) := by linarith
    have ha := mul_le_mul hxlog'.2 hb (by positivity) (hposLog₁.trans hxlog'.2)
    have hU := add_le_add hrlog'.2 htlog'
    apply mul_le_mul ha (by linarith [hU]) (by positivity)
    exact (mul_nonneg hposLog₁ (by positivity)).trans ha


private theorem lower_curve_integral (l r : ℚ) :
    (∫ x in (l:ℝ)..(r:ℝ), lowerCurve l r x) =
      (((r-l)/6 * (lowerCubic l r l + 4*lowerCubic l r ((l+r)/2) +
        lowerCubic l r r) : ℚ):ℝ) := by
  push_cast
  rw [← lowerCurve_at, ← lowerCurve_at, ← lowerCurve_at]
  push_cast
  have hs := cubic_integral (l:ℝ) (r:ℝ) (1/(1+r))
    ((logLower (1+l):ℝ) - l/(1+r)) (-1/(2+l)^2) (1/(2+l)+l/(2+l)^2)
    (-1/(3+r)) ((logLower ((3+height)/(3+r)):ℝ) + r/(3+r))
  convert hs using 1
  · apply intervalIntegral.integral_congr
    intro x hx
    dsimp [lowerCurve]
    ring
  · unfold lowerCurve
    ring

private theorem upper_curve_integral (l r : ℚ) :
    (∫ x in (l:ℝ)..(r:ℝ), upperCurve l r x) =
      (((r-l)/6 * (upperCubic l r l + 4*upperCubic l r ((l+r)/2) +
        upperCubic l r r) : ℚ):ℝ) := by
  push_cast
  rw [← upperCurve_at, ← upperCurve_at, ← upperCurve_at]
  push_cast
  have hs := cubic_integral (l:ℝ) (r:ℝ) (1/(1+l))
    ((logUpper (1+l):ℝ) - l/(1+l)) (-1/((2+l)*(2+r)))
    (1/(2+l)+l/((2+l)*(2+r))) (-1/(3+l)-1/(1+(height:ℝ)-r))
    ((logUpper ((3+height)/(3+r)):ℝ) + r/(3+l) +
      (logUpper (1+height-r):ℝ) + r/(1+(height:ℝ)-r))
  convert hs using 1
  · apply intervalIntegral.integral_congr
    intro x hx
    dsimp [upperCurve]
    ring
  · unfold upperCurve
    ring

private theorem cell_continuity (j l r : ℝ) (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ (height:ℝ)) :
    IntervalIntegrable (integrand j) MeasureTheory.volume l r := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hlr]
  intro x hx
  have hx₁ := hx.1
  have hx₂ := hx.2
  unfold integrand
  have hh : (0:ℝ) ≤ (height:ℝ) := by norm_num [height]
  have hx₀ : 0 ≤ x := hl.trans hx₁
  have hp : (3+(height:ℝ))/(3+x) ≠ 0 := by positivity
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := first | positivity | linarith)

/-- The two integrals in the manuscript, bounded directly on 24 rational
cells. The proof uses elementary logarithm estimates and cubic integrals. -/
theorem log_integrals :
    0.0320 < (∫ x in (0:ℝ)..(height:ℝ), integrand 0 x) ∧
    (∫ x in (0:ℝ)..(height:ℝ), integrand 1 x) < 0.1292 := by
  have hnode (i : ℕ) (hi : i < 24) :
      0 ≤ node i ∧ node i ≤ node (i+1) ∧ node (i+1) ≤ height := by
    have hi' : (i:ℚ) ≤ 23 := by exact_mod_cast (show i ≤ 23 by omega)
    unfold node height
    push_cast
    have hi₀ : (0:ℚ) ≤ i := Nat.cast_nonneg i
    exact ⟨div_nonneg (mul_nonneg hi₀ (by norm_num)) (by norm_num),
      by linarith, by linarith⟩
  have hcont (j : ℝ) (i : ℕ) (hi : i < 24) :
      IntervalIntegrable (integrand j) MeasureTheory.volume
        ((node i : ℚ):ℝ) ((node (i+1) : ℚ):ℝ) := by
    rcases hnode i hi with ⟨a,b,c⟩
    apply cell_continuity <;> exact_mod_cast ‹_›
  have hcell₀ (i : ℕ) (hi : i < 24) :
      (cellMass lowerCubic i : ℝ) ≤ ∫ x in (node i : ℝ)..(node (i+1):ℝ), integrand 0 x := by
    rcases hnode i hi with ⟨a,b,c⟩
    unfold cellMass
    rw [← lower_curve_integral]
    apply intervalIntegral.integral_mono_on (Rat.cast_le.mpr b)
      (show IntervalIntegrable _ _ _ _ from (by unfold lowerCurve; fun_prop : Continuous _).intervalIntegrable _ _)
      (hcont 0 i hi)
    intro x hx
    exact (local_envelope _ _ a c hx.1 hx.2).1
  have hcell₁ (i : ℕ) (hi : i < 24) :
      (∫ x in (node i : ℝ)..(node (i+1):ℝ), integrand 1 x) ≤ (cellMass upperCubic i : ℝ) := by
    rcases hnode i hi with ⟨a,b,c⟩
    unfold cellMass
    rw [← upper_curve_integral]
    apply intervalIntegral.integral_mono_on (Rat.cast_le.mpr b) (hcont 1 i hi)
      (show IntervalIntegrable _ _ _ _ from (by unfold upperCurve; fun_prop : Continuous _).intervalIntegrable _ _)
    intro x hx
    exact (local_envelope _ _ a c hx.1 hx.2).2
  have hS₀ := Finset.sum_le_sum (s := range 24) fun i hi => hcell₀ i (mem_range.mp hi)
  have hS₁ := Finset.sum_le_sum (s := range 24) fun i hi => hcell₁ i (mem_range.mp hi)
  have htol₀ := Rat.cast_lt (K := ℝ) |>.mpr rational_grid_margins.1
  have htol₁ := Rat.cast_lt (K := ℝ) |>.mpr rational_grid_margins.2
  push_cast at htol₀ htol₁
  have hj₀ := intervalIntegral.sum_integral_adjacent_intervals (hcont 0)
  have hj₁ := intervalIntegral.sum_integral_adjacent_intervals (hcont 1)
  rw [hj₀] at hS₀
  rw [hj₁] at hS₁
  norm_num [node] at hS₀ hS₁ htol₀ htol₁ ⊢
  exact ⟨htol₀.trans_le hS₀, hS₁.trans_lt htol₁⟩

end ChenSections.UpperQuadrature

