import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! The ordinary sieve rows in §2. The two principal kernels differ by the constant A. -/
namespace ChenSections.LowerRowProof
open Real intervalIntegral
open scoped BigOperators
noncomputable section

structure Coefficients where
  A : ℝ
  C : ℝ
  D : ℝ

def smallPrimes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def density (p : ℕ) : ℚ := 1/((p:ℚ)-1)
def survival (head : List ℕ) : ℚ := (head.map fun p => 1-density p).prod
def tailBlock (k m : ℕ) : List ℕ := (smallPrimes.take m).drop k
def pairSum {α : Type*} [AddCommMonoid α] (f : ℕ → ℕ → α) : List ℕ → α
  | [] => 0
  | p :: ps => (ps.map (f p)).sum + pairSum f ps
def blockDensity (s : List ℕ) : ℚ := (s.map density).sum
def trivialMass (s : List ℕ) : ℚ :=
  1 - blockDensity s + pairSum (fun p q => density p * density q) s
def singletonMass (s : List ℕ) (p : ℕ) : ℚ :=
  (1-density p) * (1-blockDensity s+density p)
def pairedMass (p q : ℕ) : ℚ := (1-density p)*(1-density q)
def totalMass (s : List ℕ) : ℚ :=
  trivialMass s + (s.map (singletonMass s)).sum + pairSum pairedMass s
def logMoment (s : List ℕ) : ℝ :=
  (s.map fun p => (singletonMass s p : ℝ)*log p).sum +
  pairSum (fun p q => (pairedMass p q : ℝ)*(log p + log q)) s
def headScale (k : ℕ) : ℚ := 6 * 2^k * survival (smallPrimes.take k) / survival smallPrimes

def coefficients (k m j : ℕ) : Coefficients :=
  let head := smallPrimes.take k
  let tail := tailBlock k m
  let K := (headScale k : ℝ)*exp (-42.83/2)
  ⟨((survival head * trivialMass tail / survival smallPrimes : ℚ):ℝ) +
    0.61*K*(totalMass tail : ℝ),
    K * max 0 ((totalMass tail : ℝ)*(-0.29+0.00001+(50/193)/2*(head.map (fun p : ℕ => log (p:ℝ))).sum) +
      (50/193)*logMoment tail),
    K*(50/193)*j*(totalMass tail : ℝ)⟩

def oddMultiples : Coefficients := ⟨((43/(2*survival smallPrimes):ℚ):ℝ),0,0⟩

structure Row where
  u : ℚ
  w : ℚ
  k : ℕ
  m : ℕ
  j : ℕ
  sampled : Bool
  budget : ℚ
  deriving DecidableEq
def Row.coeff (r : Row) := if r.sampled then oddMultiples else coefficients r.k r.m r.j

def firstRows : List Row := [
  ⟨65/16,41/8,6,15,1,false,0.2377666⟩, ⟨41/8,51/8,5,15,1,false,0.2231419⟩,
  ⟨51/8,15/2,4,15,1,false,0.1685666⟩, ⟨15/2,9,3,15,1,false,0.1972488⟩,
  ⟨9,19/2,2,14,1,false,0.0628002⟩, ⟨19/2,10,2,12,1,false,0.0617422⟩,
  ⟨10,43/4,2,10,1,false,0.0915072⟩, ⟨43/4,23/2,2,8,1,false,0.0913098⟩,
  ⟨23/2,12,2,7,1,false,0.0614721⟩, ⟨12,25/2,2,6,1,false,0.0625158⟩,
  ⟨25/2,51/4,2,5,1,false,0.0316416⟩, ⟨51/4,53/4,1,5,1,false,0.0642538⟩,
  ⟨53/4,14,1,4,1,false,0.1002641⟩, ⟨14,243/16,1,3,1,false,0.1736711⟩]
def squareRows : List Row := [
  ⟨65/16,19/4,3,15,2,false,0.0027913⟩, ⟨19/4,11/2,2,10,2,false,0.0014211⟩,
  ⟨11/2,25/4,2,7,2,false,0.0006528⟩, ⟨25/4,15/2,1,4,2,false,0.0004511⟩,
  ⟨15/2,17/2,0,2,2,false,0.0001570⟩, ⟨17/2,41/4,0,1,2,false,0.0002810⟩,
  ⟨41/4,14,0,0,2,true,0.0004175⟩, ⟨14,43/2,0,0,2,true,0.0000070⟩]

def weight (j : ℕ) (a : Coefficients) (t : ℝ) : ℝ :=
  (if j=1 then a.A else 0) + a.A/(exp t-1) + exp t*(a.C+a.D*t)
def positiveSlope (a : Coefficients) (t : ℝ) : ℝ := exp t*(a.C+(t+1)*a.D)
def negativeSlope (a : Coefficients) (t : ℝ) : ℝ := a.A*exp t/(exp t-1)^2
def rho (t : ℝ) : ℝ := 3/25*t*exp (-t/2)
def variationPrimitive (a : Coefficients) (t : ℝ) : ℝ :=
  2*exp (t/2)*((a.C+a.D)*(t-2)+a.D*(t^2-4*t+8))
def positiveVariation (a : Coefficients) (u w : ℝ) : ℝ :=
  (3/25)*(variationPrimitive a w - variationPrimitive a u)
def negativeVariation (a : Coefficients) (u w : ℝ) : ℝ :=
  rho u*a.A*(1/(exp u-1)-1/(exp w-1))
def integralBound (j : ℕ) (a : Coefficients) (u w : ℝ) : ℝ :=
  a.A*((if j=1 then log (w/u) else 0) +
    (exp (-u)*(1/u-1/(u*w)) - exp (-w)*(1/w-1/(u*w)))/(1-exp (-u))) +
    a.D*(exp w-exp u) + a.C*(exp w*(1/w+1/(u*w))-exp u*(1/u+1/(u*w)))

theorem weight_hasDerivAt (j : ℕ) (a : Coefficients) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (weight j a) (positiveSlope a t-negativeSlope a t) t := by
  have he : exp t - 1 ≠ 0 := by have := Real.one_lt_exp_iff.mpr ht; linarith
  unfold weight positiveSlope negativeSlope
  convert (((hasDerivAt_const t (if j=1 then a.A else 0)).add
    ((hasDerivAt_const t a.A).div ((Real.hasDerivAt_exp t).sub_const 1) he)).add
    ((Real.hasDerivAt_exp t).mul (((hasDerivAt_id t).const_mul a.D).const_add a.C))) using 1 <;>
    first | rfl | (simp only [id_eq]; ring)

theorem weight_continuousOn (j : ℕ) (a : Coefficients) {u w : ℝ} (hu : 0 < u) :
    ContinuousOn (weight j a) (Set.Icc u w) :=
  fun _ hx => (weight_hasDerivAt j a (hu.trans_le hx.1)).continuousAt.continuousWithinAt

private def chord (u w t : ℝ) : ℝ := (u+w-t)/(u*w)

private theorem chord_dominates {u w t : ℝ} (hu : 0 < u) (hut : u ≤ t) (htw : t ≤ w) :
    1/t ≤ chord u w t := by
  unfold chord
  have ht := hu.trans_le hut
  have hw := ht.trans_le htw
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hut) (sub_nonneg.mpr htw)]

private def majorant (j : ℕ) (a : Coefficients) (u w t : ℝ) : ℝ :=
  (if j=1 then a.A else 0)/t +
    a.A/(1-exp (-u))*(exp (-t)*chord u w t) +
    a.D*exp t + a.C*(exp t*chord u w t)

private theorem weight_majorized (j : ℕ) (a : Coefficients) (hA : 0 ≤ a.A) (hC : 0 ≤ a.C)
    {u w t : ℝ} (hu : 0 < u) (hut : u ≤ t) (htw : t ≤ w) :
    weight j a t / t ≤ majorant j a u w t := by
  have ht := hu.trans_le hut
  have he : 0 < exp t-1 := by linarith [Real.one_lt_exp_iff.mpr ht]
  have hd : 0 < 1-exp (-u) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)]
  have het : exp (-t) ≤ exp (-u) := Real.exp_le_exp.mpr (neg_le_neg hut)
  have heid : a.A/(exp t-1) = a.A*exp (-t)/(1-exp (-t)) := by
    rw [Real.exp_neg]
    field_simp
  have hpiece : a.A/(exp t-1)/t ≤ a.A/(1-exp (-u))*(exp (-t)*chord u w t) := by
    rw [heid, div_eq_mul_inv _ t]
    calc
      _ ≤ a.A*exp (-t)/(1-exp (-u)) * (1/t) := by
        rw [one_div]
        gcongr
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_left (chord_dominates hu hut htw)
          (show 0 ≤ a.A * exp (-t) / (1-exp (-u)) by positivity)
        convert H using 1 <;> ring
  have hCpart := mul_le_mul_of_nonneg_left (chord_dominates hu hut htw)
    (show 0 ≤ a.C*exp t by positivity)
  unfold weight majorant
  have htid : exp t*(a.C+a.D*t)/t = a.C*exp t*(1/t)+a.D*exp t := by field_simp
  rw [add_div, add_div, htid]
  linarith

private def primitive (j : ℕ) (a : Coefficients) (u w t : ℝ) : ℝ :=
  (if j=1 then a.A else 0)*log t +
    (a.A/(1-exp (-u))/(u*w))*(exp (-t)*(t+1-u-w)) +
    a.D*exp t + (a.C/(u*w))*(exp t*(u+w+1-t))

private theorem primitive_hasDerivAt (j : ℕ) (a : Coefficients) {u w t : ℝ} (ht : 0 < t) :
    HasDerivAt (primitive j a u w) (majorant j a u w t) t := by
  unfold primitive majorant chord
  have ene := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
  have h₁ := (Real.hasDerivAt_log ht.ne').const_mul (if j=1 then a.A else 0)
  have h₂ := (ene.mul ((((hasDerivAt_id t).add_const 1).sub_const u).sub_const w)).const_mul
    (a.A/(1-exp (-u))/(u*w))
  have h₃ := (Real.hasDerivAt_exp t).const_mul a.D
  have h₄ := ((Real.hasDerivAt_exp t).mul ((hasDerivAt_id t).const_sub (u+w+1))).const_mul (a.C/(u*w))
  convert (((h₁.add h₂).add h₃).add h₄) using 1 <;>
    first | rfl | (split_ifs <;> simp only [id_eq, Function.comp_apply, mul_one, mul_zero, zero_mul] <;> ring)

theorem integral_le (j : ℕ) (a : Coefficients) {u w : ℝ} (hu : 0 < u) (huw : u ≤ w)
    (hA : 0 ≤ a.A) (hC : 0 ≤ a.C) :
    (∫ t in u..w, weight j a t / t) ≤ integralBound j a u w := by
  have hi : ContinuousOn (fun t => weight j a t/t) (Set.Icc u w) :=
    (weight_continuousOn j a hu).div continuousOn_id (fun t ht => (hu.trans_le ht.1).ne')
  have hmaj : ContinuousOn (majorant j a u w) (Set.Icc u w) := by
    unfold majorant chord
    have hnz : ∀ t ∈ Set.Icc u w, t ≠ 0 := fun _ ht => (hu.trans_le ht.1).ne'
    fun_prop (disch := assumption)
  calc
    _ ≤ ∫ t in u..w, majorant j a u w t :=
      integral_mono_on huw (hi.intervalIntegrable_of_Icc huw) (hmaj.intervalIntegrable_of_Icc huw)
        (fun t ht => weight_majorized j a hA hC hu ht.1 ht.2)
    _ = primitive j a u w w - primitive j a u w u :=
      integral_eq_sub_of_hasDerivAt (fun t ht => primitive_hasDerivAt j a
        (hu.trans_le ((Set.uIcc_of_le huw) ▸ ht).1)) (hmaj.intervalIntegrable_of_Icc huw)
    _ = _ := by
      have hw := hu.trans_le huw
      have hd : 0 < 1-exp (-u) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)]
      unfold primitive integralBound
      rw [Real.log_div (hu.trans_le huw).ne' hu.ne']
      split_ifs <;> field_simp [hw.ne', hu.ne', hd.ne'] <;> ring
end
end ChenSections.LowerRowProof

