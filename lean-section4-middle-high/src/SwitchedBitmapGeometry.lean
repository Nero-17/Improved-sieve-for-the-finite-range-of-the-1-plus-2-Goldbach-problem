import SwitchedSpectralConstants
import SwitchedGeometry

namespace UnifiedSievePilot

open Real

private theorem switchedBitmap_anchor_lower {argument bound : ℚ}
    (nonnegative : 0 ≤ argument) (bounded : argument ≤ 32)
    (checked : bound ≤ switchedSpectralTaylor (argument / 32) ^ 32) :
    (bound : ℝ) ≤ exp (argument : ℝ) :=
  ((Rat.cast_le (K := ℝ)).mpr checked).trans (switchedExp_scaled nonnegative bounded).1

private theorem switchedBitmap_anchor_upper {argument bound : ℚ}
    (nonnegative : 0 ≤ argument) (bounded : argument ≤ 32)
    (checked : switchedSpectralTaylorUpper (argument / 32) ^ 32 ≤ bound) :
    exp (argument : ℝ) ≤ (bound : ℝ) :=
  (switchedExp_scaled nonnegative bounded).2.trans ((Rat.cast_le (K := ℝ)).mpr checked)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem switchedBitmap_firstLeftFloor : 246120 ≤ exp ((77 / 288) * (46.43 : ℝ)) := by
  have result := switchedBitmap_anchor_lower (argument := (77 / 288) * 46.43) (bound := 246120)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at result ⊢
  exact result

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem switchedBitmap_firstRightRoof : exp ((77 / 288) * (46.67 : ℝ)) ≤ 262432 := by
  have result := switchedBitmap_anchor_upper (argument := (77 / 288) * 46.67) (bound := 262432)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at result ⊢
  exact result

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem switchedBitmap_secondLeftFloor : 13852250 ≤ exp ((17 / 48) * (46.43 : ℝ)) := by
  have result := switchedBitmap_anchor_lower (argument := (17 / 48) * 46.43) (bound := 13852250)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at result ⊢
  exact result

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem switchedBitmap_secondRightRoof : exp ((17 / 48) * (46.67 : ℝ)) ≤ 15081184 := by
  have result := switchedBitmap_anchor_upper (argument := (17 / 48) * 46.67) (bound := 15081184)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at result ⊢
  exact result

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem switchedBitmap_secondQuarterStart : 250100 ≤ exp ((77 / 288) * (46.49 : ℝ)) := by
  have result := switchedBitmap_anchor_lower (argument := (77 / 288) * 46.49) (bound := 250100)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at result ⊢
  exact result

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem switchedBitmap_secondMiddleStart : 254144 ≤ exp ((77 / 288) * (46.55 : ℝ)) := by
  have result := switchedBitmap_anchor_lower (argument := (77 / 288) * 46.55) (bound := 254144)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at result ⊢
  exact result

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem switchedBitmap_secondLastStart : 258254 ≤ exp ((77 / 288) * (46.61 : ℝ)) := by
  have result := switchedBitmap_anchor_lower (argument := (77 / 288) * 46.61) (bound := 258254)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at result ⊢
  exact result

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem switchedBitmap_secondQuarterEnd : exp ((17 / 48) * (46.49 : ℝ)) ≤ 14149762 := by
  have result := switchedBitmap_anchor_upper (argument := (17 / 48) * 46.49) (bound := 14149762)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at result ⊢
  exact result

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem switchedBitmap_secondMiddleEnd : exp ((17 / 48) * (46.55 : ℝ)) ≤ 14453662 := by
  have result := switchedBitmap_anchor_upper (argument := (17 / 48) * 46.55) (bound := 14453662)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at result ⊢
  exact result

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem switchedBitmap_secondLastEnd : exp ((17 / 48) * (46.61 : ℝ)) ≤ 14764090 := by
  have result := switchedBitmap_anchor_upper (argument := (17 / 48) * 46.61) (bound := 14764090)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at result ⊢
  exact result

#print axioms switchedBitmap_secondRightRoof

end UnifiedSievePilot
