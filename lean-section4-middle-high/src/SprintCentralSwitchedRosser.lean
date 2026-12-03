import RevisedRosserMediumUpperCertificate

namespace RosserMediumSqrtChain

open RosserLogCertificate RosserMomentBridge

private theorem groups_reciprocal_lower (groups : List Group) (left initial right : ℕ)
    (atLeft : ((initial : ℝ) / scale) ≤ reciprocalProduct left)
    (linked : LinkedGroups left initial right groups)
    (checked : checkGroups cachedPairs groups = true) :
    ((groups.foldl (fun _ group => group.final) initial : ℕ) : ℝ) / scale ≤ reciprocalProduct right := by
  induction groups generalizing left initial with
  | nil =>
    change left = right at linked
    subst right
    exact atLeft
  | cons group groups ih =>
    obtain ⟨leftEq, initialEq, interval, width, points, later⟩ := linked
    simp only [checkGroups, RosserScan.forceNat_eq, Bool.and_eq_true] at checked
    have start : ((group.initial : ℝ) / scale) ≤ reciprocalProduct group.base := by
      simpa only [leftEq, initialEq] using atLeft
    have step := group_sound group ⟨interval, width⟩ points checked.1 start
    exact ih group.top group.final step.1 later checked.2

theorem allGroups_reciprocal_lower (groups : List Group) (left initial right : ℕ)
    (atLeft : ((initial : ℝ) / scale) ≤ reciprocalProduct left)
    (linked : LinkedGroups left initial right groups)
    (checked : allGroups groups = true) :
    ((groups.foldl (fun _ group => group.final) initial : ℕ) : ℝ) / scale ≤ reciprocalProduct right := by
  simp only [allGroups, RosserCachedSieve.withMasks_eq] at checked
  exact groups_reciprocal_lower groups left initial right atLeft linked checked

end RosserMediumSqrtChain

namespace UnifiedSievePilot

open Finset Real RosserLogCertificate RosserMomentBridge

-- The continuation datum is the same Apache-2.0 Formalpedia row used by
-- RevisedSelbergVolumeRosserTail, upstream blob 04664c3c1f87240b82791e3e6270042120f2e6bb.
private def centralSwitchedRosserFollowing : List RosserMediumSqrtChain.Group :=
  [⟨2492615, 2511434, 703162898651021431, 702803546075980634,
    [⟨2492615, 2511434, 703162898651021431, 702803546075980634⟩]⟩]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem centralSwitchedRosserFollowing_checked :
    RosserMediumSqrtChain.allGroups centralSwitchedRosserFollowing = true := by
  decide +kernel

private def centralSwitchedRosserGroups : List RosserMediumSqrtChain.Group :=
  RosserMediumSqrtCertificate.certifiedGroups ++ centralSwitchedRosserFollowing

private theorem centralSwitchedRosserGroups_checked :
    RosserMediumSqrtChain.allGroups centralSwitchedRosserGroups = true :=
  RosserMediumSqrtChain.allGroups_append_true RosserMediumSqrtCertificate.all_checks
    centralSwitchedRosserFollowing_checked

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem centralSwitchedRosserGroups_linked :
    RosserMediumSqrtChain.linkedGroups 4533 1227903923884082104 2511434 centralSwitchedRosserGroups = true := by
  decide +kernel

private theorem centralSwitchedRosserInitial :
    (1227903923884082104 : ℝ) / scale ≤ reciprocalProduct 4533 := by
  simpa only [RosserLogCertificate.scale, Nat.cast_pow, Nat.cast_ofNat, reciprocalProduct] using
    RosserProductCertificate.reciprocal_4533_lower

theorem centralSwitched_rosserProduct_upper {cutoff : ℝ}
    (lower : 4500 ≤ cutoff) (upper : cutoff ≤ 2511434) :
    (∏ p ∈ Nat.primesLE ⌊cutoff⌋₊, (p : ℝ) / ((p : ℝ) - 1)) ≤
      exp eulerMascheroniConstant * log cutoff + 2 * exp eulerMascheroniConstant / sqrt cutoff := by
  by_cases early : cutoff ≤ 4533
  · exact (RosserProductCertificate.product_bound_4500_to_4533 cutoff lower early).le
  exact (RosserMediumSqrtChain.allGroups_sound centralSwitchedRosserGroups 4533
    1227903923884082104 2511434 centralSwitchedRosserInitial
    (RosserMediumSqrtChain.linkedGroups_sound _ _ _ _ centralSwitchedRosserGroups_linked)
    centralSwitchedRosserGroups_checked cutoff (lt_of_not_ge early) upper).le

/-- The last exact reciprocal-product tick of the finite Rosser certificate. -/
theorem centralSwitched_rosserAnchor_tick :
    (702803546075980634 : ℝ) / scale ≤ reciprocalProduct 2511434 := by
  have endTick : centralSwitchedRosserGroups.foldl (fun _ group => group.final) 1227903923884082104 =
      702803546075980634 := by
    decide +kernel
  have bound := RosserMediumSqrtChain.allGroups_reciprocal_lower centralSwitchedRosserGroups 4533
    1227903923884082104 2511434 centralSwitchedRosserInitial
    (RosserMediumSqrtChain.linkedGroups_sound _ _ _ _ centralSwitchedRosserGroups_linked)
    centralSwitchedRosserGroups_checked
  rw [endTick] at bound
  exact bound

#print axioms centralSwitched_rosserProduct_upper
#print axioms centralSwitched_rosserAnchor_tick

end UnifiedSievePilot
