import ChenSections.LowerRowProofInterval
namespace ChenSections.LowerRowProof
open Real Finset
noncomputable section
namespace Bound

private def eLower : ℚ := 363916618873/133877442384 - 1/10^20
private def eUpper : ℚ := 363916618873/133877442384 + 1/10^20
private theorem e_bounds : (eLower:ℝ) ≤ exp 1 ∧ exp 1 ≤ (eUpper:ℝ) := by
  have h := abs_le.mp Real.exp_one_near_20
  unfold eLower eUpper
  push_cast
  constructor <;> linarith

private def expInteger (n : ℕ) : Bound (exp (n:ℝ)) where
  lo := eLower^n
  hi := eUpper^n
  valid := true
  sound _ := by
    rw [show (n:ℝ) = n*1 by ring, Real.exp_nat_mul]
    push_cast
    exact ⟨pow_le_pow_left₀ (by norm_num [eLower]) e_bounds.1 n,
      pow_le_pow_left₀ (Real.exp_pos _).le e_bounds.2 n⟩

/-- Rational witnesses for the positive fractional powers are checked against
the independent 20-decimal enclosure for e by taking integer powers. -/
private def expFraction (n d : ℕ) (lo hi : ℚ) : Bound (exp ((n:ℝ)/d)) where
  lo := lo
  hi := hi
  valid := decide (0 < d ∧ 0 ≤ lo ∧ 0 ≤ hi ∧ lo^d ≤ eLower^n ∧ eUpper^n ≤ hi^d)
  sound h := by
    obtain ⟨hd,hl,hh,hlo,hhi⟩ := of_decide_eq_true h
    have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hpow : exp ((n:ℝ)/d)^d = exp 1^n := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      field_simp
    have h₁ : (lo:ℝ)^d ≤ (eLower:ℝ)^n := by exact_mod_cast hlo
    have h₂ : (eUpper:ℝ)^n ≤ (hi:ℝ)^d := by exact_mod_cast hhi
    have hl' : (0:ℝ) ≤ lo := by exact_mod_cast hl
    have hh' : (0:ℝ) ≤ hi := by exact_mod_cast hh
    constructor
    · apply (pow_le_pow_iff_left₀ hl' (Real.exp_pos _).le hd.ne').mp
      rw [hpow]
      exact h₁.trans (pow_le_pow_left₀ (by norm_num [eLower]) e_bounds.1 n)
    · apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le hh' hd.ne').mp
      rw [hpow]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le e_bounds.2 n).trans h₂

/-- The table proposes enclosures. Their power tests determine validity. -/
private def fracWitness (n d : ℕ) : ℚ × ℚ :=
  match n,d with
  | 1, 16 => (1.064494458917849, 1.064494458917869)
  | 1, 8 => (1.133148453066816, 1.133148453066836)
  | 3, 8 => (1.454991414618191, 1.454991414618211)
  | 1, 2 => (1.648721270700118, 1.648721270700138)
  | 0, 1 => (0.999999999999990, 1.000000000000010)
  | 3, 4 => (2.117000016612665, 2.117000016612685)
  | 1, 4 => (1.284025416687731, 1.284025416687751)
  | 3, 16 => (1.206230249420971, 1.206230249420991)
  | 1, 32 => (1.031743407499093, 1.031743407499113)
  | 9, 16 => (1.755054656960289, 1.755054656960308)
  | 5, 8 => (1.868245957432212, 1.868245957432232)
  | 19, 32 => (1.810766072119377, 1.810766072119397)
  | 83, 200 => (1.514370740692038, 1.514370740692058)
  | _,_ => (0, 4)

def exponential (q : ℚ) : Bound (exp (q:ℝ)) :=
  let d := q.den
  let k := q.num.natAbs / d
  let n := q.num.natAbs % d
  let nums := fracWitness n d
  let f := expFraction n d nums.1 nums.2
  let a := (expInteger k).mul f
  let t : ℚ := k + (n:ℚ)/d
  let b : Bound (exp (t:ℝ)) := a.transport (by dsimp [t]; push_cast; rw [Real.exp_add])
  if q < 0 then
    let c := b.invPos
    { lo := c.round.lo, hi := c.round.hi
      valid := c.round.valid && decide (q = -t)
      sound h := by
        obtain ⟨hc,he⟩ := Bool.and_eq_true_iff.mp h
        have hq := congrArg (fun v : ℚ => (v:ℝ)) (of_decide_eq_true he)
        rw [hq, Rat.cast_neg, Real.exp_neg, ← one_div]
        exact c.round.sound hc }
  else
    { lo := b.round.lo, hi := b.round.hi
      valid := b.round.valid && decide (q = t)
      sound h := by
        obtain ⟨hb,he⟩ := Bool.and_eq_true_iff.mp h
        rw [of_decide_eq_true he]
        exact b.round.sound hb }

/-- Positive logarithms are range-reduced to [1,2) and evaluated by the
odd-power series, with its proven positive geometric tail. -/
def logarithm (q : ℚ) : Bound (log (q:ℝ)) :=
  let k := Nat.log2 ⌊q⌋₊
  let v : ℚ := q/(2^k)
  let x : ℚ := (v-1)/(v+1)
  let p := 2* ∑ i ∈ range 18, x^(2*i+1)/(2*i+1)
  let r := 2*x^37/(1-x^2)
  Bound.round {
    lo := k*(0.6931471803:ℚ)+p
    hi := k*(0.6931471808:ℚ)+p+r
    valid := decide (0 ≤ x ∧ x < 1 ∧ (1+x)/(1-x) = v ∧ 0 < v ∧ q=2^k*v)
    sound h := by
      obtain ⟨hx₀,hx,he,hv,hq⟩ := of_decide_eq_true h
      have xr₀ : (0:ℝ) ≤ x := by exact_mod_cast hx₀
      have xr : (x:ℝ) < 1 := by exact_mod_cast hx
      have H := Real.sum_range_le_log_div xr₀ xr 18
      have U := Real.log_div_le_sum_range_add xr₀ xr 18
      have Hx : (1+(x:ℝ))/(1-x) = (v:ℝ) := by exact_mod_cast he
      rw [Hx] at H U
      have Hq : (q:ℝ) = (2:ℝ)^k*v := by exact_mod_cast hq
      rw [Hq, Real.log_mul (by positivity) (show (v:ℝ) ≠ 0 by exact_mod_cast hv.ne'), Real.log_pow]
      have L := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k)
      have R := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) k)
      dsimp [p,r]
      push_cast
      norm_num only [Nat.reduceMul, Nat.reduceAdd] at U
      constructor
      · linarith
      · rw [mul_div_assoc (2:ℝ) ((x:ℝ)^37) (1-(x:ℝ)^2)]
        linarith }

end Bound
end
end ChenSections.LowerRowProof

