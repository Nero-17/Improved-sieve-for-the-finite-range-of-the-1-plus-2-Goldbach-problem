import ChenSections.LowerRowProof
import ChenSections.LowerRowProofTrans
namespace ChenSections.LowerRowProof
open Real
noncomputable section
local infixl:65 " +ᵇ " => Bound.add
local infixl:65 " -ᵇ " => Bound.sub
local infixl:70 " *ᵇ " => Bound.mul
local infixl:70 " /ᵇ " => Bound.divPos
private abbrev Q := Bound.exact
private abbrev E := Bound.exponential
private abbrev L := Bound.logarithm

private def sumBound {f : ℕ → ℝ} (b : ∀ p, Bound (f p)) :
    (s : List ℕ) → Bound ((s.map f).sum)
  | [] => (Q 0).transport (by simp)
  | p :: rest => b p +ᵇ sumBound b rest
private def pairBound {f : ℕ → ℕ → ℝ} (b : ∀ p q, Bound (f p q)) :
    (s : List ℕ) → Bound (pairSum f s)
  | [] => (Q 0).transport (by simp [pairSum])
  | p :: rest => sumBound (b p) rest +ᵇ pairBound b rest
private def logNat (p : ℕ) : Bound (log (p:ℝ)) := (L (p:ℚ)).transport (by simp)
private def momentBound (s : List ℕ) : Bound (logMoment s) :=
  sumBound (fun p => Q (singletonMass s p) *ᵇ logNat p) s +ᵇ
  pairBound (fun p q => Q (pairedMass p q) *ᵇ (logNat p +ᵇ logNat q)) s
structure CoeffBounds (a : Coefficients) where
  A : Bound a.A
  C : Bound a.C
  D : Bound a.D

def coefficientBounds (k m j : ℕ) : CoeffBounds (coefficients k m j) :=
  let s := tailBlock k m
  let head := smallPrimes.take k
  let K := Q (headScale k) *ᵇ (E (-42.83/2)).transport
    (show exp ((-42.83/2:ℚ):ℝ) = exp (-42.83/2) by norm_num)
  let scale := (Q (50/193)).transport (show ((50/193:ℚ):ℝ) = 50/193 by norm_num)
  let base := (Q (-0.29+0.00001)).transport
    (show ((-0.29+0.00001:ℚ):ℝ) = -0.29+0.00001 by norm_num)
  let halfScale := (Q ((50/193)/2)).transport
    (show (((50/193)/2:ℚ):ℝ) = (50/193)/2 by norm_num)
  let mass := Q (totalMass s)
  let principal := Q (survival head * trivialMass s / survival smallPrimes)
  let pole := (Q 0.61).transport (show ((0.61:ℚ):ℝ)=(0.61:ℝ) by norm_num)
  let upper := K *ᵇ (mass *ᵇ (base +ᵇ halfScale *ᵇ sumBound logNat head) +ᵇ
      scale *ᵇ momentBound s).maxZero
  let j' := (Q (j:ℚ)).transport (show ((j:ℚ):ℝ)=(j:ℝ) by simp)
  ⟨(principal +ᵇ pole *ᵇ K *ᵇ mass).round, upper.round, (K *ᵇ scale *ᵇ j' *ᵇ mass).round⟩

def rowBounds (r : Row) : CoeffBounds r.coeff :=
  if h : r.sampled = true then
    { A := (Q (43/(2*survival smallPrimes))).transport (by simp [Row.coeff,h,oddMultiples])
      C := (Q 0).transport (by simp [Row.coeff,h,oddMultiples])
      D := (Q 0).transport (by simp [Row.coeff,h,oddMultiples]) }
  else
    let a := coefficientBounds r.k r.m r.j
    { A := a.A.transport (by simp [Row.coeff,h])
      C := a.C.transport (by simp [Row.coeff,h])
      D := a.D.transport (by simp [Row.coeff,h]) }

private def weightBox (j : ℕ) {a : Coefficients} (b : CoeffBounds a) (t : ℚ) :
    Bound (weight j a (t:ℝ)) :=
  ((Bound.choose (j=1) b.A (Q 0)) +ᵇ b.A /ᵇ (E t -ᵇ Q 1) +ᵇ E t *ᵇ (b.C +ᵇ b.D *ᵇ Q t)).transport
    (by simp only [weight,Rat.cast_one,Rat.cast_zero])
private def expNeg (t : ℚ) : Bound (exp (-(t:ℝ))) := (E (-t)).transport (by push_cast; rfl)
private def expHalf (t : ℚ) : Bound (exp ((t:ℝ)/2)) := (E (t/2)).transport (by push_cast; rfl)
private def rhoBox (t : ℚ) : Bound (rho (t:ℝ)) :=
  (Q ((3/25)*t) *ᵇ E (-t/2)).transport (by unfold rho; push_cast; rfl)
private def posSlopeBox {a : Coefficients} (b : CoeffBounds a) (t : ℚ) :
    Bound (positiveSlope a t) :=
  (E t *ᵇ (b.C +ᵇ Q (t+1) *ᵇ b.D)).transport (by unfold positiveSlope; push_cast; rfl)
private def negSlopeBox {a : Coefficients} (b : CoeffBounds a) (t : ℚ) :
    Bound (negativeSlope a t) :=
  let v := E t -ᵇ Q 1
  (b.A *ᵇ E t /ᵇ (v*ᵇv)).transport (by unfold negativeSlope; push_cast; ring)

private def primitiveBox {a : Coefficients} (b : CoeffBounds a) (t : ℚ) :
    Bound (variationPrimitive a t) :=
  (Q 2 *ᵇ expHalf t *ᵇ ((b.C +ᵇ b.D) *ᵇ Q (t-2) +ᵇ b.D *ᵇ Q (t^2-4*t+8))).transport
    (by unfold variationPrimitive; push_cast; rfl)

private def posVarBox {a : Coefficients} (b : CoeffBounds a) (u w : ℚ) :
    Bound (positiveVariation a u w) :=
  (Q (3/25) *ᵇ (primitiveBox b w -ᵇ primitiveBox b u)).transport
    (by unfold positiveVariation; push_cast; rfl)

private def negVarBox {a : Coefficients} (b : CoeffBounds a) (u w : ℚ) :
    Bound (negativeVariation a u w) :=
  (rhoBox u *ᵇ b.A *ᵇ (Q 1 /ᵇ (E u -ᵇ Q 1) -ᵇ Q 1 /ᵇ (E w -ᵇ Q 1))).transport
    (by unfold negativeVariation; push_cast; rfl)

private def integralBox (j : ℕ) {a : Coefficients} (b : CoeffBounds a) (u w : ℚ) :
    Bound (integralBound j a u w) :=
  let plus := E w *ᵇ Q (1/w+1/(u*w)) -ᵇ E u *ᵇ Q (1/u+1/(u*w))
  let minus := expNeg u *ᵇ Q (1/u-1/(u*w)) -ᵇ expNeg w *ᵇ Q (1/w-1/(u*w))
  let l := (L (w/u)).transport (show log ((w/u:ℚ):ℝ) = log ((w:ℝ)/u) by push_cast; rfl)
  (b.A *ᵇ (Bound.choose (j=1) l (Q 0) +ᵇ minus /ᵇ (Q 1 -ᵇ expNeg u)) +ᵇ
    b.D *ᵇ (E w -ᵇ E u) +ᵇ b.C *ᵇ plus).transport (by unfold integralBound; push_cast; rfl)
private def provesLE {x y : ℝ} (a : Bound x) (b : Bound y) : Bool :=
  a.valid && b.valid && decide (a.hi ≤ b.lo)

private theorem provesLE_sound {x y : ℝ} (a : Bound x) (b : Bound y)
    (h : provesLE a b = true) : x ≤ y := by
  obtain ⟨h,hle⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  exact (a.sound ha).2.trans ((Rat.cast_le.mpr (of_decide_eq_true hle)).trans (b.sound hb).1)

def payPositive (r : Row) : Bool :=
  !provesLE (posSlopeBox (rowBounds r) r.w) (negSlopeBox (rowBounds r) r.w)
def payNegative (r : Row) : Bool :=
  !provesLE (negSlopeBox (rowBounds r) r.u) (posSlopeBox (rowBounds r) r.u)

theorem left_sign (r : Row) (h : payNegative r = false) :
    negativeSlope r.coeff r.u ≤ positiveSlope r.coeff r.u := by
  apply provesLE_sound (negSlopeBox (rowBounds r) r.u) (posSlopeBox (rowBounds r) r.u)
  simpa [payNegative] using h
theorem right_sign (r : Row) (h : payPositive r = false) :
    positiveSlope r.coeff r.w ≤ negativeSlope r.coeff r.w := by
  apply provesLE_sound (posSlopeBox (rowBounds r) r.w) (negSlopeBox (rowBounds r) r.w)
  simpa [payPositive] using h

def leftJump (r : Row) (previous : Option Row) : ℝ :=
  match previous with
  | none => 0
  | some p => rho r.u * |weight r.j r.coeff r.u - weight p.j p.coeff r.u|

private def jumpBox (r : Row) (previous : Option Row) : Bound (leftJump r previous) :=
  match previous with
  | none => (Q 0).transport (by simp [leftJump])
  | some p => rhoBox r.u *ᵇ (weightBox r.j (rowBounds r) r.u -ᵇ weightBox p.j (rowBounds p) r.u).abs

def rowEnvelope (r : Row) (previous : Option Row) : ℝ :=
  integralBound r.j r.coeff r.u r.w +
  (if payPositive r then positiveVariation r.coeff r.u r.w else 0) +
  (if payNegative r then negativeVariation r.coeff r.u r.w else 0) + leftJump r previous

def envelopeBox (r : Row) (p : Option Row) : Bound (rowEnvelope r p) :=
  let b := rowBounds r
  let zero : Bound (0:ℝ) := (Q 0).transport (by norm_num)
  integralBox r.j b r.u r.w +ᵇ Bound.choose (payPositive r = true) (posVarBox b r.u r.w) zero +ᵇ
  Bound.choose (payNegative r = true) (negVarBox b r.u r.w) zero +ᵇ jumpBox r p

def certified (p : Option Row × Row) : Bool :=
  let r := p.2
  let b := rowBounds r
  let e := envelopeBox r p.1
  decide (2 ≤ r.u ∧ r.u ≤ r.w) &&
    provesLE (Q 0) b.A && provesLE (Q 0) b.C && provesLE (Q 0) b.D &&
    e.valid && decide (e.hi < r.budget)

theorem certificate_sound (p : Option Row) (r : Row) (h : certified (p,r) = true) :
    2 ≤ (r.u:ℝ) ∧ (r.u:ℝ) ≤ r.w ∧ 0 ≤ r.coeff.A ∧ 0 ≤ r.coeff.C ∧
    0 ≤ r.coeff.D ∧ rowEnvelope r p < r.budget := by
  simp only [certified,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hu,hw⟩,hA⟩,hC⟩,hD⟩,hv⟩,he⟩
  refine ⟨by exact_mod_cast hu, by exact_mod_cast hw, ?_, ?_, ?_,
    ((envelopeBox r p).sound hv).2.trans_lt (Rat.cast_lt.mpr he)⟩
  all_goals first | exact_mod_cast provesLE_sound (Q 0) (rowBounds r).A hA |
    exact_mod_cast provesLE_sound (Q 0) (rowBounds r).C hC |
    exact_mod_cast provesLE_sound (Q 0) (rowBounds r).D hD

def withPrevious (rows : List Row) : List (Option Row × Row) :=
  (none :: rows.map some).zip rows

def leftEndpoint (r : Row) : ℝ := -(weight r.j r.coeff r.u) *
  (((((2 :: smallPrimes).map (fun p => 1/(p:ℚ))).sum):ℝ) - log (r.u:ℝ) - 0.26157)

def leftEndpointBox (r : Row) : Bound (leftEndpoint r) :=
  ((weightBox r.j (rowBounds r) r.u).neg *ᵇ
    (Q (((2 :: smallPrimes).map (fun p => 1/(p:ℚ))).sum) -ᵇ L r.u -ᵇ Q 0.26157)).transport
    (by unfold leftEndpoint; norm_num)
def rightEndpoint (r : Row) : ℝ := rho r.w * weight r.j r.coeff r.w
def rightEndpointBox (r : Row) : Bound (rightEndpoint r) :=
  rhoBox r.w *ᵇ weightBox r.j (rowBounds r) r.w

end
end ChenSections.LowerRowProof

