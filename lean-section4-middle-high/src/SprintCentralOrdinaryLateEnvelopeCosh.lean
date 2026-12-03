import SprintCentralOrdinaryLateEnvelopeArithmetic
import SprintTailDistributionAngularCompare
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Real ChenSections.LowerRowProof

open private centralLateAPExpRational centralLateAPExpRational_sound from SprintCentralOrdinaryLateEnvelopeArithmetic
open private tailCoshRemainder_mono from SprintTailDistributionAngularCompare

noncomputable section

/-- Enclose the even residual at a single upper endpoint, preserving the
cancellation between the hyperbolic cosine and its quadratic terms. -/
def centralLateAPCoshRemainder {x : ℝ} (argument : Bound x) : Bound (sprintTailCoshRemainder x) :=
  let endpoint := argument.hi
  let upper := ((centralLateAPExpRational endpoint).2 + (centralLateAPExpRational (-endpoint)).2) / 2 -
    1 - endpoint^2 / 2
  (⟨0, upper, argument.valid && decide (0 ≤ argument.lo), fun checked => by
    obtain ⟨valid, nonnegative⟩ := Bool.and_eq_true_iff.mp checked
    have values := argument.sound valid
    have xNN := ((Rat.cast_nonneg (K := ℝ)).mpr (of_decide_eq_true nonnegative)).trans values.1
    have endpointNN := xNN.trans values.2
    have lower := tailCoshRemainder_mono (show (0 : ℝ) ∈ Set.Ici 0 by simp) xNN xNN
    have compared := tailCoshRemainder_mono xNN endpointNN values.2
    refine ⟨by simpa [sprintTailCoshRemainder] using lower, compared.trans ?_⟩
    have forward := (centralLateAPExpRational_sound endpoint).2
    have backward := (centralLateAPExpRational_sound (-endpoint)).2
    rw [Rat.cast_neg] at backward
    unfold sprintTailCoshRemainder
    rw [Real.cosh_eq]
    unfold upper
    push_cast
    linarith only [forward, backward]⟩ : Bound (sprintTailCoshRemainder x)).round

#print axioms centralLateAPCoshRemainder

end

end UnifiedSievePilot
