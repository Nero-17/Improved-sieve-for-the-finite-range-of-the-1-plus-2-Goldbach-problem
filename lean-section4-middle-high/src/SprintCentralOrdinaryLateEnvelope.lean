import SprintCentralOrdinaryLateEnvelopeCosh
import SprintCentralOrdinaryLastPrimeMass

namespace UnifiedSievePilot

open Real Finset ChenSections.LowerRowProof

noncomputable section

/-- The symbolic operations used by both the real error formula and its
directed rational evaluation. -/
inductive CentralLateAPExpression where
  | literal (value : ℚ)
  | length
  | logScaledLength
  | log251
  | charge (group : Fin 3) (right : Bool)
  | harmonicPrefix (group : Fin 3) (right : Bool)
  | add (left right : CentralLateAPExpression)
  | neg (argument : CentralLateAPExpression)
  | mul (left right : CentralLateAPExpression)
  | div (numerator denominator : CentralLateAPExpression)
  | pow (argument : CentralLateAPExpression) (degree : ℕ)
  | exp (argument : CentralLateAPExpression)
  | coshRemainder (argument : CentralLateAPExpression)

namespace CentralLateAPExpression

instance : Add CentralLateAPExpression := ⟨.add⟩
instance : Neg CentralLateAPExpression := ⟨.neg⟩
instance : Sub CentralLateAPExpression := ⟨fun x y => .add x (.neg y)⟩
instance : Mul CentralLateAPExpression := ⟨.mul⟩
instance : Div CentralLateAPExpression := ⟨.div⟩
instance : Pow CentralLateAPExpression ℕ := ⟨.pow⟩

def endpoint (group : Fin 3) (right : Bool) : ℕ :=
  if right then centralLastPrimeGroupRight group else centralLastPrimeGroupLeft group

private def endpointTable : ℕ → ℚ × ℚ
  | 11 => (236704 / 29961, 2927 / 2310)
  | 29 => (242384896 / 22920165, 9920878441 / 6469693230)
  | 31 => (484769792 / 44312319, 314016924901 / 200560490130)
  | 53 => (5708649070592 / 463285295145, 54766551458687142251 / 32589158477190044730)
  | 59 => (11417298141184 / 910595235285, 3263815694539731437539 / 1922760350154212639070)
  | 251 => (28894903933533295219454878493963148328960 / 1724059173446613396299726212116932219187, 127481213388730094387574491762427398558670880386099197492420857967672913078767287785638923719256027501 / 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230)
  | _ => (0, 0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem endpointTable_sound (group : Fin 3) (right : Bool) :
    endpointTable (endpoint group right) =
      (centralLastPrimeMaxCharge (endpoint group right), tailLastPrimeReciprocalPrefix (endpoint group right)) := by
  fin_cases group <;> cases right <;> decide +kernel

/-- Interpret the five-term formula over the reals. The endpoint leaves are
the actual charge and reciprocal-prefix definitions. -/
def evaluate (height : ℝ) : CentralLateAPExpression → ℝ
  | .literal q => q
  | .length => height
  | .logScaledLength => log ((3 / 32 : ℝ) * height)
  | .log251 => log (251 : ℝ)
  | .charge group right => centralLastPrimeMaxCharge (endpoint group right)
  | .harmonicPrefix group right => tailLastPrimeReciprocalPrefix (endpoint group right)
  | .add x y => evaluate height x + evaluate height y
  | .neg x => -evaluate height x
  | .mul x y => evaluate height x * evaluate height y
  | .div x y => evaluate height x / evaluate height y
  | .pow x degree => evaluate height x ^ degree
  | .exp x => Real.exp (evaluate height x)
  | .coshRemainder x => sprintTailCoshRemainder (evaluate height x)

def enclosure {height : ℝ} (heightBox : Bound height) (logBox : Bound (log ((3 / 32 : ℝ) * height))) :
    (formula : CentralLateAPExpression) → Bound (evaluate height formula)
  | .literal q => Bound.exact q
  | .length => heightBox
  | .logScaledLength => logBox
  | .log251 => centralLateAPLog251
  | .charge group right =>
      (Bound.exact (endpointTable (endpoint group right)).1).transport
        (by rw [endpointTable_sound]; rfl)
  | .harmonicPrefix group right =>
      (Bound.exact (endpointTable (endpoint group right)).2).transport
        (by rw [endpointTable_sound]; rfl)
  | .add x y => ((enclosure heightBox logBox x).add (enclosure heightBox logBox y)).round
  | .neg x => (enclosure heightBox logBox x).neg
  | .mul x y => ((enclosure heightBox logBox x).mul (enclosure heightBox logBox y)).round
  | .div x y => ((enclosure heightBox logBox x).divPos (enclosure heightBox logBox y)).round
  | .pow x degree => centralLateAPPow (enclosure heightBox logBox x) degree
  | .exp x => centralLateAPExp (enclosure heightBox logBox x)
  | .coshRemainder x => centralLateAPCoshRemainder (enclosure heightBox logBox x)

private def a : CentralLateAPExpression := .literal (3 / 32)
private def c : CentralLateAPExpression := .literal (21 / 80)
private def t : CentralLateAPExpression := .literal (0.475 / 0.998529)
private def markedWidth : CentralLateAPExpression := (t - c) * .length / .literal 3

private def primeCount (width : CentralLateAPExpression) : CentralLateAPExpression :=
  (.literal 1 + .literal 1.5 / width) / width

private def inverseLevel (level : CentralLateAPExpression) : CentralLateAPExpression :=
  .literal 1.02 / level * (.literal 1 + .literal 1 / (level - .literal 4)) +
    .literal 1 / (.literal 2 * a * .length)

private def endpointMean (group : Fin 3) (endpointValue : Bool → CentralLateAPExpression) : CentralLateAPExpression :=
  .literal (1 - centralLastPrimeGroupWeight group) * endpointValue false +
    .literal (centralLastPrimeGroupWeight group) * endpointValue true

private def remainingLevel (group : Fin 3) (right : Bool) : CentralLateAPExpression :=
  (t - .literal 2 * a) * .length - .charge group right - .literal 4

private def reciprocalWindow (group : Fin 3) (right : Bool) : CentralLateAPExpression :=
  .logScaledLength + .literal 0.26282 - .harmonicPrefix group right

private def groupRejections (group : Fin 3) : CentralLateAPExpression :=
  .literal (centralLastPrimeGroupCap group) *
    endpointMean group (fun right => inverseLevel (t * .length - .charge group right)) *
    endpointMean group (fun right => .coshRemainder (reciprocalWindow group right))

private def groupTriples (pairsActive : Bool) (group : Fin 3) : CentralLateAPExpression :=
  if group = 0 ∨ (group = 1 ∧ pairsActive = true) then
    .literal (1.1 * 3 * (if group = 0 then 25 else 60) / 4) *
      primeCount markedWidth ^ (2 : ℕ) * .exp (-markedWidth) / remainingLevel group true
  else
    .literal (centralLastPrimeGroupCap group / 4) *
      endpointMean group (fun right => .literal 1 / remainingLevel group right) *
      endpointMean group (fun right => reciprocalWindow group right ^ (2 : ℕ))

private def groupElementary (group : Fin 3) : CentralLateAPExpression :=
  let short := primeCount (a * .length)
  let charge := CentralLateAPExpression.charge group true
  .literal (centralLastPrimeGroupCap group) *
    (.exp (-(t * .length - charge) / .literal 2) +
      .exp ((.literal 3 * a - t) * .length + charge) * short ^ (3 : ℕ) / .literal 6 +
      .exp (.literal (-4)) * primeCount (remainingLevel group true) * short ^ (2 : ℕ) / .literal 4)

/-- The three contributions from one last-prime group. -/
def groupCost (pairsActive : Bool) (group : Fin 3) : CentralLateAPExpression :=
  groupRejections group + groupTriples pairsActive group + groupElementary group

def tailCost : CentralLateAPExpression :=
  let nu := .literal 0.475 - .literal 3 * a
  let kappa := a * .exp (.literal 0.0014) / .log251
  let reach := kappa * .length
  .literal 0.0001455 * (.exp (-(nu * .length) / .literal 2) +
    inverseLevel (nu * .length) * ((reach - .literal 1) ^ (2 : ℕ) / (.literal 2 * reach)))

def singletonCost : CentralLateAPExpression :=
  let decay := .exp (-markedWidth)
  let markCount := primeCount markedWidth
  .literal 1.5 * decay * markCount * (markCount + decay) *
    (.exp (-(c * .length) / .literal 6) + primeCount (c * .length / .literal 2))

def weightedCost (pairsActive : Bool) : CentralLateAPExpression :=
  let gamma := (.literal 15 * a / .literal 0.7397) * .literal (50 / 193) * t * .exp (.literal (-0.0756))
  let decay := .literal 0.5 - t - .literal 0.0007
  gamma * .length ^ (3 : ℕ) * .exp (-(decay * .length)) *
    (groupCost pairsActive 0 + groupCost pairsActive 1 + groupCost pairsActive 2 +
      tailCost + singletonCost) + .literal 0.004

end CentralLateAPExpression

/-- The normalized late AP envelope, with the second group's pair-count
bound active at and above the prescribed height 134. -/
def centralOrdinaryLateAPEnvelope (height : ℝ) : ℝ :=
  if height < 134 then (CentralLateAPExpression.weightedCost false).evaluate height
  else (CentralLateAPExpression.weightedCost true).evaluate height

#print axioms CentralLateAPExpression.enclosure

end

end UnifiedSievePilot
