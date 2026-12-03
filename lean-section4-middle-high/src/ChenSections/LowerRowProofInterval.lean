import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
namespace ChenSections.LowerRowProof
open Real Finset
noncomputable section

/-- Directed rational enclosures. The check records positive divisors and
the rational tests at transcendental leaves. Arithmetic is checked by Lean. -/
structure Bound (x : ℝ) where
  lo : ℚ
  hi : ℚ
  valid : Bool
  sound : valid = true → (lo : ℝ) ≤ x ∧ x ≤ hi

namespace Bound
def transport {x y : ℝ} (a : Bound x) (h : x = y) : Bound y :=
  ⟨a.lo,a.hi,a.valid,fun hv => h ▸ a.sound hv⟩
def exact (q : ℚ) : Bound (q : ℝ) := ⟨q,q,true,fun _ => ⟨le_rfl,le_rfl⟩⟩
def choose (p : Prop) [Decidable p] {x y : ℝ} (a : Bound x) (b : Bound y) :
    Bound (if p then x else y) :=
  if h : p then a.transport (by simp [h]) else b.transport (by simp [h])
def add {x y} (a : Bound x) (b : Bound y) : Bound (x+y) where
  lo := a.lo+b.lo
  hi := a.hi+b.hi
  valid := a.valid && b.valid
  sound h := by
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨al,au⟩ := a.sound ha
    obtain ⟨bl,bu⟩ := b.sound hb
    push_cast
    exact ⟨add_le_add al bl, add_le_add au bu⟩
def neg {x} (a : Bound x) : Bound (-x) :=
  ⟨-a.hi,-a.lo,a.valid,fun h => by
    obtain ⟨hl,hu⟩ := a.sound h
    push_cast
    exact ⟨neg_le_neg hu, neg_le_neg hl⟩⟩
def sub {x y} (a : Bound x) (b : Bound y) : Bound (x-y) := a.add b.neg

private theorem corner_upper {l u a b x y : ℝ} (hx : l ≤ x ∧ x ≤ u)
    (hy : a ≤ y ∧ y ≤ b) :
    x*y ≤ max (max (l*a) (l*b)) (max (u*a) (u*b)) := by
  by_cases hn : 0 ≤ y
  · apply le_trans (mul_le_mul_of_nonneg_right hx.2 hn)
    apply le_trans _ (le_max_right _ _)
    by_cases hp : 0 ≤ u
    · exact (mul_le_mul_of_nonneg_left hy.2 hp).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge hp)).trans (le_max_left _ _)
  · apply le_trans (mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge hn))
    apply le_trans _ (le_max_left _ _)
    by_cases hp : 0 ≤ l
    · exact (mul_le_mul_of_nonneg_left hy.2 hp).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge hp)).trans (le_max_left _ _)

def mul {x y} (a : Bound x) (b : Bound y) : Bound (x*y) where
  lo := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
  hi := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
  valid := a.valid && b.valid
  sound h := by
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    have hx := a.sound ha
    have hy := b.sound hb
    push_cast
    refine ⟨?_, corner_upper hx hy⟩
    have hn := corner_upper hx (show -(b.hi:ℝ) ≤ -y ∧ -y ≤ -(b.lo:ℝ) from
      ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩)
    simp only [mul_neg, max_neg_neg, neg_le_neg_iff] at hn
    simpa only [min_comm (a.lo*b.hi:ℝ) (a.lo*b.lo:ℝ),
      min_comm (a.hi*b.hi:ℝ) (a.hi*b.lo:ℝ)] using hn

def invPos {x} (a : Bound x) : Bound (1/x) where
  lo := 1/a.hi
  hi := 1/a.lo
  valid := a.valid && decide (0 < a.lo)
  sound h := by
    obtain ⟨ha,hs⟩ := Bool.and_eq_true_iff.mp h
    have hp : (0:ℝ) < a.lo := Rat.cast_pos.mpr (of_decide_eq_true hs)
    have hx := a.sound ha
    push_cast
    exact ⟨one_div_le_one_div_of_le (hp.trans_le hx.1) hx.2,
      one_div_le_one_div_of_le hp hx.1⟩
def divPos {x y} (a : Bound x) (b : Bound y) : Bound (x/y) :=
  (a.mul b.invPos).transport (by ring)

def abs {x} (a : Bound x) : Bound |x| where
  lo := 0
  hi := max (-a.lo) a.hi
  valid := a.valid
  sound h := by
    have hb := a.sound h
    push_cast
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by grind, by grind⟩⟩
def maxZero {x} (a : Bound x) : Bound (max 0 x) where
  lo := max 0 a.lo
  hi := max 0 a.hi
  valid := a.valid
  sound h := by
    have hb := a.sound h
    push_cast
    exact ⟨max_le_max_left _ hb.1,max_le_max_left _ hb.2⟩

/-- Keep intermediate denominators small while rounding outwards. -/
def round {x} (a : Bound x) : Bound x where
  lo := ⌊a.lo * (10^22:ℚ)⌋/(10^22:ℚ)
  hi := ⌈a.hi * (10^22:ℚ)⌉/(10^22:ℚ)
  valid := a.valid
  sound h := by
    have lo : (⌊a.lo*(10^22:ℚ)⌋ : ℚ)/(10^22:ℚ) ≤ a.lo := by
      apply (div_le_iff₀ (by norm_num)).mpr
      exact Int.floor_le _
    have hi : a.hi ≤ (⌈a.hi*(10^22:ℚ)⌉ : ℚ)/(10^22:ℚ) := by
      apply (le_div_iff₀ (by norm_num)).mpr
      exact Int.le_ceil _
    exact ⟨(Rat.cast_le.mpr lo).trans (a.sound h).1,
      (a.sound h).2.trans (Rat.cast_le.mpr hi)⟩

end Bound
end
end ChenSections.LowerRowProof

