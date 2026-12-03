import PilotMarkedBandEndpoint
import PilotMarkedBandGeometry79

namespace UnifiedSievePilot

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band0 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((13929 / 3200 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((2270763 / 512000 : ℚ) : ℝ)) :
    ((3798278998 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3803173215 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 77 84 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge0 pilotMarkedPhysicalFloorCap79Edge1).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 83) (last := 83)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band0 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band1 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((2270763 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((1156443 / 256000 : ℚ) : ℝ)) :
    ((3783246528 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3788218049 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 84 91 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge1 pilotMarkedPhysicalFloorCap79Edge2).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 89) (last := 89)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band1 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band2 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((1156443 / 256000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((2355009 / 512000 : ℚ) : ℝ)) :
    ((3764707952 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3769774807 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 91 99 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge2 pilotMarkedPhysicalFloorCap79Edge3).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 97) (last := 97)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band2 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band3 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((2355009 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((599283 / 128000 : ℚ) : ℝ)) :
    ((3743575525 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3761116239 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 99 107 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge3 pilotMarkedPhysicalFloorCap79Edge4).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 101) (last := 107)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band3 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band4 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((599283 / 128000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((487851 / 102400 : ℚ) : ℝ)) :
    ((3731824721 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3744782970 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 107 117 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge4 pilotMarkedPhysicalFloorCap79Edge5).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 109) (last := 113)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band4 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band5 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((487851 / 102400 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((1240689 / 256000 : ℚ) : ℝ)) :
    ((3706668730 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3712034051 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 117 127 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge5 pilotMarkedPhysicalFloorCap79Edge6).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 127) (last := 127)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band5 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band6 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((1240689 / 256000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((2523501 / 512000 : ℚ) : ℝ)) :
    ((3690344405 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3705389475 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 127 138 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge6 pilotMarkedPhysicalFloorCap79Edge7).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 131) (last := 137)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band6 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band7 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((2523501 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((320703 / 64000 : ℚ) : ℝ)) :
    ((3672260110 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3692688251 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 138 150 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge7 pilotMarkedPhysicalFloorCap79Edge8).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 139) (last := 149)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band7 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band8 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((320703 / 64000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((2607747 / 512000 : ℚ) : ℝ)) :
    ((3660995949 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3674945397 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 150 162 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge8 pilotMarkedPhysicalFloorCap79Edge9).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 151) (last := 157)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band8 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band9 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((2607747 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((264987 / 51200 : ℚ) : ℝ)) :
    ((3640094422 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3658560060 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 162 176 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge9 pilotMarkedPhysicalFloorCap79Edge10).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 163) (last := 173)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band9 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band10 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((264987 / 51200 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((2691993 / 512000 : ℚ) : ℝ)) :
    ((3618775914 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3638496721 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 176 192 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge10 pilotMarkedPhysicalFloorCap79Edge11).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 179) (last := 191)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band10 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band11 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((2691993 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((683529 / 128000 : ℚ) : ℝ)) :
    ((3609938655 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3622361220 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 192 208 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge11 pilotMarkedPhysicalFloorCap79Edge12).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 193) (last := 199)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band11 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band12 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((683529 / 128000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((2776239 / 512000 : ℚ) : ℝ)) :
    ((3585414221 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3603255168 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 208 226 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge12 pilotMarkedPhysicalFloorCap79Edge13).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 211) (last := 223)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band12 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band13 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((2776239 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((1409181 / 256000 : ℚ) : ℝ)) :
    ((3568695469 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3587593740 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 226 245 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge13 pilotMarkedPhysicalFloorCap79Edge14).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 227) (last := 241)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band13 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band14 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((1409181 / 256000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((572097 / 102400 : ℚ) : ℝ)) :
    ((3549880673 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3566058938 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 245 266 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge14 pilotMarkedPhysicalFloorCap79Edge15).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 251) (last := 263)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band14 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band15 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((572097 / 102400 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((181413 / 32000 : ℚ) : ℝ)) :
    ((3534095003 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3551218904 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 266 289 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge15 pilotMarkedPhysicalFloorCap79Edge16).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 269) (last := 283)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band15 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band16 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((181413 / 32000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((2944731 / 512000 : ℚ) : ℝ)) :
    ((3512394316 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3532907091 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 289 314 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge16 pilotMarkedPhysicalFloorCap79Edge17).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 293) (last := 313)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band16 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band17 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((2944731 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((1493427 / 256000 : ℚ) : ℝ)) :
    ((3496482246 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3516037761 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 314 341 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge17 pilotMarkedPhysicalFloorCap79Edge18).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 317) (last := 337)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band17 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band18 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((1493427 / 256000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((3028977 / 512000 : ℚ) : ℝ)) :
    ((3478115044 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3496662786 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 341 370 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge18 pilotMarkedPhysicalFloorCap79Edge19).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 347) (last := 367)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band18 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band19 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((3028977 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((30711 / 5120 : ℚ) : ℝ)) :
    ((3459032645 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3481180969 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 370 402 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge19 pilotMarkedPhysicalFloorCap79Edge20).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 373) (last := 401)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band19 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band20 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((30711 / 5120 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((3113223 / 512000 : ℚ) : ℝ)) :
    ((3442496720 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3461438793 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 402 437 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge20 pilotMarkedPhysicalFloorCap79Edge21).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 409) (last := 433)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band20 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band21 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((3113223 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((1577673 / 256000 : ℚ) : ℝ)) :
    ((3426215968 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3446271821 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 437 474 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge21 pilotMarkedPhysicalFloorCap79Edge22).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 439) (last := 467)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band21 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band22 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((1577673 / 256000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((3197469 / 512000 : ℚ) : ℝ)) :
    ((3407667883 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3427587188 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 474 515 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge22 pilotMarkedPhysicalFloorCap79Edge23).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 479) (last := 509)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band22 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band23 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((3197469 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((404949 / 64000 : ℚ) : ℝ)) :
    ((3388258617 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3409577879 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 515 559 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge23 pilotMarkedPhysicalFloorCap79Edge24).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 521) (last := 557)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band23 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band24 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((404949 / 64000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((656343 / 102400 : ℚ) : ℝ)) :
    ((3369743960 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3392965583 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 559 607 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge24 pilotMarkedPhysicalFloorCap79Edge25).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 563) (last := 607)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band24 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band25 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((656343 / 102400 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((1661919 / 256000 : ℚ) : ℝ)) :
    ((3352041022 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3374734319 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 607 659 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge25 pilotMarkedPhysicalFloorCap79Edge26).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 613) (last := 659)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band25 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band26 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((1661919 / 256000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((3365961 / 512000 : ℚ) : ℝ)) :
    ((3336290000 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3358580708 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 659 716 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge26 pilotMarkedPhysicalFloorCap79Edge27).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 661) (last := 709)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band26 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band27 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((3365961 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((852021 / 128000 : ℚ) : ℝ)) :
    ((3317676276 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3340558955 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 716 777 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge27 pilotMarkedPhysicalFloorCap79Edge28).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 719) (last := 773)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band27 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band28 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((852021 / 128000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((3450207 / 512000 : ℚ) : ℝ)) :
    ((3300030000 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3321196005 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 777 844 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge28 pilotMarkedPhysicalFloorCap79Edge29).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 787) (last := 839)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band28 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band29 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((3450207 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((349233 / 51200 : ℚ) : ℝ)) :
    ((3282297459 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3303940530 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 844 916 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge29 pilotMarkedPhysicalFloorCap79Edge30).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 853) (last := 911)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band29 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band30 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((349233 / 51200 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((3534453 / 512000 : ℚ) : ℝ)) :
    ((3264168741 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3287971691 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 916 995 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge30 pilotMarkedPhysicalFloorCap79Edge31).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 919) (last := 991)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band30 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band31 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((3534453 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((13971 / 2000 : ℚ) : ℝ)) :
    ((3247850762 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3270516227 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 995 1080 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge31 pilotMarkedPhysicalFloorCap79Edge32).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 997) (last := 1069)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band31 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band32 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((13971 / 2000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((3618699 / 512000 : ℚ) : ℝ)) :
    ((3228222407 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3251997668 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 1080 1173 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge32 pilotMarkedPhysicalFloorCap79Edge33).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 1087) (last := 1171)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band32 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band33 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((3618699 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((1830411 / 256000 : ℚ) : ℝ)) :
    ((3212616189 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3234226095 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 1173 1274 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge33 pilotMarkedPhysicalFloorCap79Edge34).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 1181) (last := 1259)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band33 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band34 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((1830411 / 256000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((740589 / 102400 : ℚ) : ℝ)) :
    ((3192695853 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3217480426 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 1274 1383 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge34 pilotMarkedPhysicalFloorCap79Edge35).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 1277) (last := 1381)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band34 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band35 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((740589 / 102400 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((936267 / 128000 : ℚ) : ℝ)) :
    ((3175036937 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3197929511 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 1383 1502 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge35 pilotMarkedPhysicalFloorCap79Edge36).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 1399) (last := 1499)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band35 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band36 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((936267 / 128000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((3787191 / 512000 : ℚ) : ℝ)) :
    ((3157388949 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3181427692 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 1502 1630 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge36 pilotMarkedPhysicalFloorCap79Edge37).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 1511) (last := 1627)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band36 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band37 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((3787191 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((1914657 / 256000 : ℚ) : ℝ)) :
    ((3140587821 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3164266001 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 1630 1770 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge37 pilotMarkedPhysicalFloorCap79Edge38).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 1637) (last := 1759)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band37 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band38 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((1914657 / 256000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((3871437 / 512000 : ℚ) : ℝ)) :
    ((3122511744 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3146682703 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 1770 1922 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge38 pilotMarkedPhysicalFloorCap79Edge39).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 1777) (last := 1913)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band38 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band39 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((3871437 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((97839 / 12800 : ℚ) : ℝ)) :
    ((3103762027 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3128874378 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 1922 2087 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge39 pilotMarkedPhysicalFloorCap79Edge40).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 1931) (last := 2087)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band39 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band40 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((97839 / 12800 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((3955683 / 512000 : ℚ) : ℝ)) :
    ((3087469342 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3112022550 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 2087 2266 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge40 pilotMarkedPhysicalFloorCap79Edge41).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 2089) (last := 2251)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band40 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band41 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((3955683 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((1998903 / 256000 : ℚ) : ℝ)) :
    ((3068434192 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3094501254 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 2266 2460 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge41 pilotMarkedPhysicalFloorCap79Edge42).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 2267) (last := 2459)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band41 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band42 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((1998903 / 256000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((4039929 / 512000 : ℚ) : ℝ)) :
    ((3050622827 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3076385662 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 2460 2671 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge42 pilotMarkedPhysicalFloorCap79Edge43).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 2467) (last := 2671)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band42 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band43 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((4039929 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((1020513 / 128000 : ℚ) : ℝ)) :
    ((3033129227 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3058881071 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 2671 2900 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge43 pilotMarkedPhysicalFloorCap79Edge44).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 2677) (last := 2897)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band43 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band44 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((1020513 / 128000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((164967 / 20480 : ℚ) : ℝ)) :
    ((3015987032 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3041514900 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 2900 3149 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge44 pilotMarkedPhysicalFloorCap79Edge45).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 2903) (last := 3137)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band44 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band45 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((164967 / 20480 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((2083149 / 256000 : ℚ) : ℝ)) :
    ((2997825339 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3023135586 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 3149 3419 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge45 pilotMarkedPhysicalFloorCap79Edge46).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 3163) (last := 3413)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band45 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band46 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((2083149 / 256000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((4208421 / 512000 : ℚ) : ℝ)) :
    ((2979912216 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((3005583932 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 3419 3712 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge46 pilotMarkedPhysicalFloorCap79Edge47).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 3433) (last := 3709)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band46 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band47 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((4208421 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((265659 / 32000 : ℚ) : ℝ)) :
    ((2962195356 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2988437949 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 3712 4031 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge47 pilotMarkedPhysicalFloorCap79Edge48).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 3719) (last := 4027)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band47 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band48 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((265659 / 32000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((4292667 / 512000 : ℚ) : ℝ)) :
    ((2944442267 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2970221724 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 4031 4376 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge48 pilotMarkedPhysicalFloorCap79Edge49).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 4049) (last := 4373)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band48 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band49 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((4292667 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((433479 / 51200 : ℚ) : ℝ)) :
    ((2926586172 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2952847168 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 4376 4752 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge49 pilotMarkedPhysicalFloorCap79Edge50).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 4391) (last := 4751)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band49 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band50 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((433479 / 51200 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((4376913 / 512000 : ℚ) : ℝ)) :
    ((2909092322 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2935602563 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 4752 5159 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge50 pilotMarkedPhysicalFloorCap79Edge51).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 4759) (last := 5153)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band50 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band51 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((4376913 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((1104759 / 128000 : ℚ) : ℝ)) :
    ((2891521981 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2917977817 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 5159 5602 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge51 pilotMarkedPhysicalFloorCap79Edge52).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 5167) (last := 5591)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band51 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band52 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((1104759 / 128000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((4461159 / 512000 : ℚ) : ℝ)) :
    ((2873498710 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2899856309 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 5602 6082 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge52 pilotMarkedPhysicalFloorCap79Edge53).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 5623) (last := 6079)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band52 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band53 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((4461159 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((2251641 / 256000 : ℚ) : ℝ)) :
    ((2855820934 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2882796413 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 6082 6604 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge53 pilotMarkedPhysicalFloorCap79Edge54).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 6089) (last := 6599)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band53 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band54 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((2251641 / 256000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((909081 / 102400 : ℚ) : ℝ)) :
    ((2838277926 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2865302128 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 6604 7170 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge54 pilotMarkedPhysicalFloorCap79Edge55).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 6607) (last := 7159)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band54 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band55 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((909081 / 102400 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((573441 / 64000 : ℚ) : ℝ)) :
    ((2820943627 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2847570871 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 7170 7785 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge55 pilotMarkedPhysicalFloorCap79Edge56).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 7177) (last := 7759)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band55 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band56 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((573441 / 64000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((4629651 / 512000 : ℚ) : ℝ)) :
    ((2802645568 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2830036906 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 7785 8453 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge56 pilotMarkedPhysicalFloorCap79Edge57).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 7789) (last := 8447)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band56 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band57 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((4629651 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((2335887 / 256000 : ℚ) : ℝ)) :
    ((2784886998 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2812304983 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 8453 9177 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge57 pilotMarkedPhysicalFloorCap79Edge58).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 8461) (last := 9173)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band57 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band58 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((2335887 / 256000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((4713897 / 512000 : ℚ) : ℝ)) :
    ((2767396656 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2794805784 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 9177 9964 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge58 pilotMarkedPhysicalFloorCap79Edge59).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 9181) (last := 9949)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band58 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band59 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((4713897 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((237801 / 25600 : ℚ) : ℝ)) :
    ((2749739647 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2777204861 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 9964 10819 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge59 pilotMarkedPhysicalFloorCap79Edge60).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 9967) (last := 10799)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band59 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band60 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((237801 / 25600 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((4798143 / 512000 : ℚ) : ℝ)) :
    ((2731690157 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2759391971 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 10819 11747 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge60 pilotMarkedPhysicalFloorCap79Edge61).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 10831) (last := 11743)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band60 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band61 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((4798143 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((2420133 / 256000 : ℚ) : ℝ)) :
    ((2714088438 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2741449806 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 11747 12754 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge61 pilotMarkedPhysicalFloorCap79Edge62).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 11777) (last := 12743)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band61 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band62 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((2420133 / 256000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((4882389 / 512000 : ℚ) : ℝ)) :
    ((2696286779 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2724322816 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 12754 13848 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge62 pilotMarkedPhysicalFloorCap79Edge63).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 12757) (last := 13841)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band62 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band63 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((4882389 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((153891 / 16000 : ℚ) : ℝ)) :
    ((2678522503 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2706569506 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 13848 15035 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge63 pilotMarkedPhysicalFloorCap79Edge64).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 13859) (last := 15031)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band63 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band64 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((153891 / 16000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((993327 / 102400 : ℚ) : ℝ)) :
    ((2660815129 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2688861671 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 15035 16325 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge64 pilotMarkedPhysicalFloorCap79Edge65).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 15053) (last := 16319)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band64 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band65 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((993327 / 102400 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((2504379 / 256000 : ℚ) : ℝ)) :
    ((2643160863 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2671374999 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 16325 17724 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge65 pilotMarkedPhysicalFloorCap79Edge66).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 16333) (last := 17713)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band65 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band66 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((2504379 / 256000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((5050881 / 512000 : ℚ) : ℝ)) :
    ((2625384280 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2653801801 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 17724 19244 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge66 pilotMarkedPhysicalFloorCap79Edge67).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 17729) (last := 19237)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band66 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band67 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((5050881 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((1273251 / 128000 : ℚ) : ℝ)) :
    ((2607660513 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2636176476 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 19244 20895 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge67 pilotMarkedPhysicalFloorCap79Edge68).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 19249) (last := 20887)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band67 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band68 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((1273251 / 128000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((5135127 / 512000 : ℚ) : ℝ)) :
    ((2589932228 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2618574912 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 20895 22686 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge68 pilotMarkedPhysicalFloorCap79Edge69).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 20897) (last := 22679)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band68 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band69 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((5135127 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((20709 / 2048 : ℚ) : ℝ)) :
    ((2572149237 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2600927009 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 22686 24632 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge69 pilotMarkedPhysicalFloorCap79Edge70).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 22691) (last := 24631)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band69 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band70 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((20709 / 2048 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((5219373 / 512000 : ℚ) : ℝ)) :
    ((2554479075 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2583105373 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 24632 26744 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge70 pilotMarkedPhysicalFloorCap79Edge71).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 24659) (last := 26737)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band70 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band71 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((5219373 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((657687 / 64000 : ℚ) : ℝ)) :
    ((2536735215 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2565593284 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 26744 29037 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge71 pilotMarkedPhysicalFloorCap79Edge72).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 26759) (last := 29033)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band71 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band72 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((657687 / 64000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((5303619 / 512000 : ℚ) : ℝ)) :
    ((2519053981 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2547925108 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 29037 31527 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge72 pilotMarkedPhysicalFloorCap79Edge73).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 29059) (last := 31517)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band72 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band73 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((5303619 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((2672871 / 256000 : ℚ) : ℝ)) :
    ((2501262772 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2530431441 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 31527 34231 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge73 pilotMarkedPhysicalFloorCap79Edge74).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 31531) (last := 34231)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band73 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band74 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((2672871 / 256000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((1077573 / 102400 : ℚ) : ℝ)) :
    ((2483585767 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2512689216 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 34231 37166 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge74 pilotMarkedPhysicalFloorCap79Edge75).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 34253) (last := 37159)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band74 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band75 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((1077573 / 102400 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((1357497 / 128000 : ℚ) : ℝ)) :
    ((2465836429 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2495171595 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 37166 40353 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge75 pilotMarkedPhysicalFloorCap79Edge76).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 37171) (last := 40351)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band75 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band76 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((1357497 / 128000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((5472111 / 512000 : ℚ) : ℝ)) :
    ((2448166718 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2477550860 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 40353 43814 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge76 pilotMarkedPhysicalFloorCap79Edge77).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 40357) (last := 43801)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band76 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band77 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((5472111 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((2757117 / 256000 : ℚ) : ℝ)) :
    ((2430392727 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2459749645 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 43814 47571 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge77 pilotMarkedPhysicalFloorCap79Edge78).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 43853) (last := 47569)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band77 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band78 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((2757117 / 256000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((5556357 / 512000 : ℚ) : ℝ)) :
    ((2412677710 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2442267238 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 47571 51650 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge78 pilotMarkedPhysicalFloorCap79Edge79).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 47581) (last := 51647)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band78 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band79 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((5556357 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((69981 / 6400 : ℚ) : ℝ)) :
    ((2395045670 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2424647588 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 51650 56079 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge79 pilotMarkedPhysicalFloorCap79Edge80).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 51659) (last := 56053)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band79 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band80 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((69981 / 6400 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((5640603 / 512000 : ℚ) : ℝ)) :
    ((2377229169 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2407048993 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 56079 60888 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge80 pilotMarkedPhysicalFloorCap79Edge81).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 56081) (last := 60887)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band80 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band81 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((5640603 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((2841363 / 256000 : ℚ) : ℝ)) :
    ((2359506746 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2389424082 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 60888 66109 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge81 pilotMarkedPhysicalFloorCap79Edge82).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 60889) (last := 66109)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band81 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band82 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((2841363 / 256000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((5724849 / 512000 : ℚ) : ℝ)) :
    ((2341789926 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2371709101 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 66109 71778 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge82 pilotMarkedPhysicalFloorCap79Edge83).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 66137) (last := 71777)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band82 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band83 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((5724849 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((1441743 / 128000 : ℚ) : ℝ)) :
    ((2324067464 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2354138303 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 71778 77933 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge83 pilotMarkedPhysicalFloorCap79Edge84).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 71789) (last := 77933)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band83 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band84 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((1441743 / 128000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((1161819 / 102400 : ℚ) : ℝ)) :
    ((2306416215 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2336493315 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 77933 84616 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge84 pilotMarkedPhysicalFloorCap79Edge85).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 77951) (last := 84589)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band84 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band85 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((1161819 / 102400 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((2925609 / 256000 : ℚ) : ℝ)) :
    ((2288639423 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2318881021 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 84616 91872 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge85 pilotMarkedPhysicalFloorCap79Edge86).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 84629) (last := 91867)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band85 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band86 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((2925609 / 256000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((5893341 / 512000 : ℚ) : ℝ)) :
    ((2270945101 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2301282952 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 91872 99750 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge86 pilotMarkedPhysicalFloorCap79Edge87).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 91873) (last := 99733)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band86 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band87 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((5893341 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((741933 / 64000 : ℚ) : ℝ)) :
    ((2253194127 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2283633469 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 99750 108304 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge87 pilotMarkedPhysicalFloorCap79Edge88).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 99761) (last := 108301)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band87 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band88 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((741933 / 64000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((5977587 / 512000 : ℚ) : ℝ)) :
    ((2235494568 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2265950847 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 108304 117591 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge88 pilotMarkedPhysicalFloorCap79Edge89).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 108343) (last := 117577)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band88 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band89 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((5977587 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((601971 / 51200 : ℚ) : ℝ)) :
    ((2217758721 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2248352505 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 117591 127675 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge89 pilotMarkedPhysicalFloorCap79Edge90).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 117617) (last := 127669)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band89 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band90 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((601971 / 51200 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((6061833 / 512000 : ℚ) : ℝ)) :
    ((2200038765 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2230763964 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 127675 138623 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge90 pilotMarkedPhysicalFloorCap79Edge91).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 127679) (last := 138617)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band90 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band91 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((6061833 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((1525989 / 128000 : ℚ) : ℝ)) :
    ((2182319987 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2213133367 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 138623 150510 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge91 pilotMarkedPhysicalFloorCap79Edge92).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 138629) (last := 150503)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band91 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band92 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((1525989 / 128000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((6146079 / 512000 : ℚ) : ℝ)) :
    ((2164589598 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2195504326 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 150510 163417 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge92 pilotMarkedPhysicalFloorCap79Edge93).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 150517) (last := 163417)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band92 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band93 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((6146079 / 512000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((3094101 / 256000 : ℚ) : ℝ)) :
    ((2146873888 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2177864067 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 163417 177430 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge93 pilotMarkedPhysicalFloorCap79Edge94).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 163433) (last := 177427)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band93 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band94 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((3094101 / 256000 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((249213 / 20480 : ℚ) : ℝ)) :
    ((2129159408 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2160255608 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 177430 192644 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge94 pilotMarkedPhysicalFloorCap79Edge95).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 177431) (last := 192637)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band94 left right inside.1 inside.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedPhysicalBandCap79Band95 {length : ℝ} {mark : ℕ}
    (left : ((4643 / 100 : ℚ) : ℝ) ≤ length) (right : length ≤ ((4667 / 100 : ℚ) : ℝ))
    (aboveCap : 79 < mark) (markPrime : mark.Prime)
    (withinLeft : Real.exp ((249213 / 20480 : ℚ) : ℝ) < (mark : ℝ))
    (withinRight : (mark : ℝ) ≤ Real.exp ((98007 / 8000 : ℚ) : ℝ)) :
    ((2111436569 / 10000000000 : ℚ) : ℝ) ≤ ordinaryMarkedLevel length mark / length ∧
      ordinaryMarkedLevel length mark / length ≤ ((2142603688 / 10000000000 : ℚ) : ℝ) := by
  have member : mark ∈ markedBandPrimes 79 192644 209164 := by
    apply (mem_markedBandPrimes_physical (Real.exp_pos _).le (Real.exp_pos _).le
      pilotMarkedPhysicalFloorCap79Edge95 pilotMarkedPhysicalFloorCap79Edge96).mpr
    exact ⟨aboveCap, withinLeft, withinRight, markPrime⟩
  have inside := markedBandPrimes_between (first := 192667) (last := 209159)
    (by decide +kernel) (by decide +kernel) member
  exact pilotMarkedPhysicalLevelCap79Band95 left right inside.1 inside.2

#print axioms pilotMarkedPhysicalBandCap79Band0

end UnifiedSievePilot
