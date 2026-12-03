import PilotMarkedLowPrincipal
import PilotMarkedBandPhysical73
import PilotMarkedPrimaryActual73
import Mathlib.Tactic.FinCases

namespace UnifiedSievePilot

def pilotMarkedBandAt73 (index : Fin 96) : MarkedBandInput :=
  pilotMarkedBands73.get (Fin.cast (by rfl) index)

private theorem pilotMarkedEdgeExact73_0 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 0 = Real.exp ((13929 / 3200 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_1 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 1 = Real.exp ((2270763 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_2 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 2 = Real.exp ((1156443 / 256000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_3 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 3 = Real.exp ((2355009 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_4 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 4 = Real.exp ((599283 / 128000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_5 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 5 = Real.exp ((487851 / 102400 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_6 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 6 = Real.exp ((1240689 / 256000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_7 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 7 = Real.exp ((2523501 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_8 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 8 = Real.exp ((320703 / 64000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_9 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 9 = Real.exp ((2607747 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_10 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 10 = Real.exp ((264987 / 51200 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_11 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 11 = Real.exp ((2691993 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_12 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 12 = Real.exp ((683529 / 128000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_13 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 13 = Real.exp ((2776239 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_14 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 14 = Real.exp ((1409181 / 256000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_15 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 15 = Real.exp ((572097 / 102400 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_16 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 16 = Real.exp ((181413 / 32000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_17 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 17 = Real.exp ((2944731 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_18 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 18 = Real.exp ((1493427 / 256000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_19 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 19 = Real.exp ((3028977 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_20 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 20 = Real.exp ((30711 / 5120 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_21 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 21 = Real.exp ((3113223 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_22 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 22 = Real.exp ((1577673 / 256000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_23 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 23 = Real.exp ((3197469 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_24 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 24 = Real.exp ((404949 / 64000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_25 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 25 = Real.exp ((656343 / 102400 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_26 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 26 = Real.exp ((1661919 / 256000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_27 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 27 = Real.exp ((3365961 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_28 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 28 = Real.exp ((852021 / 128000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_29 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 29 = Real.exp ((3450207 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_30 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 30 = Real.exp ((349233 / 51200 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_31 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 31 = Real.exp ((3534453 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_32 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 32 = Real.exp ((13971 / 2000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_33 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 33 = Real.exp ((3618699 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_34 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 34 = Real.exp ((1830411 / 256000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_35 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 35 = Real.exp ((740589 / 102400 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_36 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 36 = Real.exp ((936267 / 128000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_37 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 37 = Real.exp ((3787191 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_38 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 38 = Real.exp ((1914657 / 256000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_39 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 39 = Real.exp ((3871437 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_40 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 40 = Real.exp ((97839 / 12800 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_41 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 41 = Real.exp ((3955683 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_42 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 42 = Real.exp ((1998903 / 256000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_43 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 43 = Real.exp ((4039929 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_44 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 44 = Real.exp ((1020513 / 128000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_45 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 45 = Real.exp ((164967 / 20480 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_46 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 46 = Real.exp ((2083149 / 256000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_47 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 47 = Real.exp ((4208421 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_48 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 48 = Real.exp ((265659 / 32000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_49 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 49 = Real.exp ((4292667 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_50 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 50 = Real.exp ((433479 / 51200 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_51 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 51 = Real.exp ((4376913 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_52 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 52 = Real.exp ((1104759 / 128000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_53 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 53 = Real.exp ((4461159 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_54 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 54 = Real.exp ((2251641 / 256000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_55 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 55 = Real.exp ((909081 / 102400 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_56 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 56 = Real.exp ((573441 / 64000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_57 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 57 = Real.exp ((4629651 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_58 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 58 = Real.exp ((2335887 / 256000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_59 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 59 = Real.exp ((4713897 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_60 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 60 = Real.exp ((237801 / 25600 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_61 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 61 = Real.exp ((4798143 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_62 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 62 = Real.exp ((2420133 / 256000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_63 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 63 = Real.exp ((4882389 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_64 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 64 = Real.exp ((153891 / 16000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_65 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 65 = Real.exp ((993327 / 102400 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_66 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 66 = Real.exp ((2504379 / 256000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_67 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 67 = Real.exp ((5050881 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_68 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 68 = Real.exp ((1273251 / 128000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_69 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 69 = Real.exp ((5135127 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_70 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 70 = Real.exp ((20709 / 2048 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_71 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 71 = Real.exp ((5219373 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_72 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 72 = Real.exp ((657687 / 64000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_73 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 73 = Real.exp ((5303619 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_74 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 74 = Real.exp ((2672871 / 256000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_75 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 75 = Real.exp ((1077573 / 102400 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_76 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 76 = Real.exp ((1357497 / 128000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_77 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 77 = Real.exp ((5472111 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_78 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 78 = Real.exp ((2757117 / 256000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_79 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 79 = Real.exp ((5556357 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_80 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 80 = Real.exp ((69981 / 6400 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_81 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 81 = Real.exp ((5640603 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_82 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 82 = Real.exp ((2841363 / 256000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_83 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 83 = Real.exp ((5724849 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_84 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 84 = Real.exp ((1441743 / 128000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_85 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 85 = Real.exp ((1161819 / 102400 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_86 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 86 = Real.exp ((2925609 / 256000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_87 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 87 = Real.exp ((5893341 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_88 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 88 = Real.exp ((741933 / 64000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_89 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 89 = Real.exp ((5977587 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_90 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 90 = Real.exp ((601971 / 51200 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_91 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 91 = Real.exp ((6061833 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_92 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 92 = Real.exp ((1525989 / 128000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_93 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 93 = Real.exp ((6146079 / 512000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_94 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 94 = Real.exp ((3094101 / 256000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_95 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 95 = Real.exp ((249213 / 20480 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

private theorem pilotMarkedEdgeExact73_96 :
    markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 96 = Real.exp ((98007 / 8000 : ℚ) : ℝ) := by
  unfold markedBandPhysicalEdge
  congr 1
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedBandCertificate73 {length : ℝ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ)) :
    pilotMarkedBandCertificate (length := length) (markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96) 73 pilotMarkedBandAt73 := by
  have lengthLeft : ((4643 / 100 : ℚ) : ℝ) ≤ length := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using left
  have lengthRight : length ≤ ((4667 / 100 : ℚ) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using right
  intro index
  fin_cases index
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 0⌋₊ = 77
      rw [pilotMarkedEdgeExact73_0]
      exact pilotMarkedPhysicalFloorCap73Edge0
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 1⌋₊ = 84
      rw [pilotMarkedEdgeExact73_1]
      exact pilotMarkedPhysicalFloorCap73Edge1
    · change 0 ≤ ((markedGateSample 73 3813756621 3798278998).positive : ℝ) -
        (markedGateSample 73 3813756621 3798278998).negative
      rw [pilotMarkedGateCap73Band0]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 0 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 1 at withinRight
      rw [pilotMarkedEdgeExact73_0] at withinLeft
      rw [pilotMarkedEdgeExact73_1] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band0 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3798278998 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3813756621 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 1⌋₊ = 84
      rw [pilotMarkedEdgeExact73_1]
      exact pilotMarkedPhysicalFloorCap73Edge1
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 2⌋₊ = 91
      rw [pilotMarkedEdgeExact73_2]
      exact pilotMarkedPhysicalFloorCap73Edge2
    · change 0 ≤ ((markedGateSample 73 3788218049 3783246528).positive : ℝ) -
        (markedGateSample 73 3788218049 3783246528).negative
      rw [pilotMarkedGateCap73Band1]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 1 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 2 at withinRight
      rw [pilotMarkedEdgeExact73_1] at withinLeft
      rw [pilotMarkedEdgeExact73_2] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band1 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3783246528 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3788218049 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 2⌋₊ = 91
      rw [pilotMarkedEdgeExact73_2]
      exact pilotMarkedPhysicalFloorCap73Edge2
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 3⌋₊ = 99
      rw [pilotMarkedEdgeExact73_3]
      exact pilotMarkedPhysicalFloorCap73Edge3
    · change 0 ≤ ((markedGateSample 73 3769774807 3764707952).positive : ℝ) -
        (markedGateSample 73 3769774807 3764707952).negative
      rw [pilotMarkedGateCap73Band2]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 2 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 3 at withinRight
      rw [pilotMarkedEdgeExact73_2] at withinLeft
      rw [pilotMarkedEdgeExact73_3] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band2 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3764707952 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3769774807 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 3⌋₊ = 99
      rw [pilotMarkedEdgeExact73_3]
      exact pilotMarkedPhysicalFloorCap73Edge3
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 4⌋₊ = 107
      rw [pilotMarkedEdgeExact73_4]
      exact pilotMarkedPhysicalFloorCap73Edge4
    · change 0 ≤ ((markedGateSample 73 3761116239 3743575525).positive : ℝ) -
        (markedGateSample 73 3761116239 3743575525).negative
      rw [pilotMarkedGateCap73Band3]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 3 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 4 at withinRight
      rw [pilotMarkedEdgeExact73_3] at withinLeft
      rw [pilotMarkedEdgeExact73_4] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band3 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3743575525 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3761116239 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 4⌋₊ = 107
      rw [pilotMarkedEdgeExact73_4]
      exact pilotMarkedPhysicalFloorCap73Edge4
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 5⌋₊ = 117
      rw [pilotMarkedEdgeExact73_5]
      exact pilotMarkedPhysicalFloorCap73Edge5
    · change 0 ≤ ((markedGateSample 73 3744782970 3731824721).positive : ℝ) -
        (markedGateSample 73 3744782970 3731824721).negative
      rw [pilotMarkedGateCap73Band4]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 4 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 5 at withinRight
      rw [pilotMarkedEdgeExact73_4] at withinLeft
      rw [pilotMarkedEdgeExact73_5] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band4 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3731824721 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3744782970 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 5⌋₊ = 117
      rw [pilotMarkedEdgeExact73_5]
      exact pilotMarkedPhysicalFloorCap73Edge5
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 6⌋₊ = 127
      rw [pilotMarkedEdgeExact73_6]
      exact pilotMarkedPhysicalFloorCap73Edge6
    · change 0 ≤ ((markedGateSample 73 3712034051 3706668730).positive : ℝ) -
        (markedGateSample 73 3712034051 3706668730).negative
      rw [pilotMarkedGateCap73Band5]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 5 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 6 at withinRight
      rw [pilotMarkedEdgeExact73_5] at withinLeft
      rw [pilotMarkedEdgeExact73_6] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band5 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3706668730 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3712034051 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 6⌋₊ = 127
      rw [pilotMarkedEdgeExact73_6]
      exact pilotMarkedPhysicalFloorCap73Edge6
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 7⌋₊ = 138
      rw [pilotMarkedEdgeExact73_7]
      exact pilotMarkedPhysicalFloorCap73Edge7
    · change 0 ≤ ((markedGateSample 73 3705389475 3690344405).positive : ℝ) -
        (markedGateSample 73 3705389475 3690344405).negative
      rw [pilotMarkedGateCap73Band6]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 6 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 7 at withinRight
      rw [pilotMarkedEdgeExact73_6] at withinLeft
      rw [pilotMarkedEdgeExact73_7] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band6 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3690344405 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3705389475 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 7⌋₊ = 138
      rw [pilotMarkedEdgeExact73_7]
      exact pilotMarkedPhysicalFloorCap73Edge7
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 8⌋₊ = 150
      rw [pilotMarkedEdgeExact73_8]
      exact pilotMarkedPhysicalFloorCap73Edge8
    · change 0 ≤ ((markedGateSample 73 3692688251 3672260110).positive : ℝ) -
        (markedGateSample 73 3692688251 3672260110).negative
      rw [pilotMarkedGateCap73Band7]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 7 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 8 at withinRight
      rw [pilotMarkedEdgeExact73_7] at withinLeft
      rw [pilotMarkedEdgeExact73_8] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band7 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3672260110 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3692688251 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 8⌋₊ = 150
      rw [pilotMarkedEdgeExact73_8]
      exact pilotMarkedPhysicalFloorCap73Edge8
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 9⌋₊ = 162
      rw [pilotMarkedEdgeExact73_9]
      exact pilotMarkedPhysicalFloorCap73Edge9
    · change 0 ≤ ((markedGateSample 73 3674945397 3660995949).positive : ℝ) -
        (markedGateSample 73 3674945397 3660995949).negative
      rw [pilotMarkedGateCap73Band8]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 8 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 9 at withinRight
      rw [pilotMarkedEdgeExact73_8] at withinLeft
      rw [pilotMarkedEdgeExact73_9] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band8 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3660995949 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3674945397 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 9⌋₊ = 162
      rw [pilotMarkedEdgeExact73_9]
      exact pilotMarkedPhysicalFloorCap73Edge9
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 10⌋₊ = 176
      rw [pilotMarkedEdgeExact73_10]
      exact pilotMarkedPhysicalFloorCap73Edge10
    · change 0 ≤ ((markedGateSample 73 3658560060 3640094422).positive : ℝ) -
        (markedGateSample 73 3658560060 3640094422).negative
      rw [pilotMarkedGateCap73Band9]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 9 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 10 at withinRight
      rw [pilotMarkedEdgeExact73_9] at withinLeft
      rw [pilotMarkedEdgeExact73_10] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band9 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3640094422 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3658560060 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 10⌋₊ = 176
      rw [pilotMarkedEdgeExact73_10]
      exact pilotMarkedPhysicalFloorCap73Edge10
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 11⌋₊ = 192
      rw [pilotMarkedEdgeExact73_11]
      exact pilotMarkedPhysicalFloorCap73Edge11
    · change 0 ≤ ((markedGateSample 73 3638496721 3618775914).positive : ℝ) -
        (markedGateSample 73 3638496721 3618775914).negative
      rw [pilotMarkedGateCap73Band10]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 10 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 11 at withinRight
      rw [pilotMarkedEdgeExact73_10] at withinLeft
      rw [pilotMarkedEdgeExact73_11] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band10 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3618775914 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3638496721 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 11⌋₊ = 192
      rw [pilotMarkedEdgeExact73_11]
      exact pilotMarkedPhysicalFloorCap73Edge11
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 12⌋₊ = 208
      rw [pilotMarkedEdgeExact73_12]
      exact pilotMarkedPhysicalFloorCap73Edge12
    · change 0 ≤ ((markedGateSample 73 3622361220 3609938655).positive : ℝ) -
        (markedGateSample 73 3622361220 3609938655).negative
      rw [pilotMarkedGateCap73Band11]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 11 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 12 at withinRight
      rw [pilotMarkedEdgeExact73_11] at withinLeft
      rw [pilotMarkedEdgeExact73_12] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band11 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3609938655 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3622361220 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 12⌋₊ = 208
      rw [pilotMarkedEdgeExact73_12]
      exact pilotMarkedPhysicalFloorCap73Edge12
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 13⌋₊ = 226
      rw [pilotMarkedEdgeExact73_13]
      exact pilotMarkedPhysicalFloorCap73Edge13
    · change 0 ≤ ((markedGateSample 73 3603255168 3585414221).positive : ℝ) -
        (markedGateSample 73 3603255168 3585414221).negative
      rw [pilotMarkedGateCap73Band12]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 12 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 13 at withinRight
      rw [pilotMarkedEdgeExact73_12] at withinLeft
      rw [pilotMarkedEdgeExact73_13] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band12 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3585414221 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3603255168 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 13⌋₊ = 226
      rw [pilotMarkedEdgeExact73_13]
      exact pilotMarkedPhysicalFloorCap73Edge13
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 14⌋₊ = 245
      rw [pilotMarkedEdgeExact73_14]
      exact pilotMarkedPhysicalFloorCap73Edge14
    · change 0 ≤ ((markedGateSample 73 3587593740 3568695469).positive : ℝ) -
        (markedGateSample 73 3587593740 3568695469).negative
      rw [pilotMarkedGateCap73Band13]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 13 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 14 at withinRight
      rw [pilotMarkedEdgeExact73_13] at withinLeft
      rw [pilotMarkedEdgeExact73_14] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band13 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3568695469 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3587593740 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 14⌋₊ = 245
      rw [pilotMarkedEdgeExact73_14]
      exact pilotMarkedPhysicalFloorCap73Edge14
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 15⌋₊ = 266
      rw [pilotMarkedEdgeExact73_15]
      exact pilotMarkedPhysicalFloorCap73Edge15
    · change 0 ≤ ((markedGateSample 73 3566058938 3549880673).positive : ℝ) -
        (markedGateSample 73 3566058938 3549880673).negative
      rw [pilotMarkedGateCap73Band14]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 14 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 15 at withinRight
      rw [pilotMarkedEdgeExact73_14] at withinLeft
      rw [pilotMarkedEdgeExact73_15] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band14 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3549880673 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3566058938 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 15⌋₊ = 266
      rw [pilotMarkedEdgeExact73_15]
      exact pilotMarkedPhysicalFloorCap73Edge15
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 16⌋₊ = 289
      rw [pilotMarkedEdgeExact73_16]
      exact pilotMarkedPhysicalFloorCap73Edge16
    · change 0 ≤ ((markedGateSample 73 3551218904 3534095003).positive : ℝ) -
        (markedGateSample 73 3551218904 3534095003).negative
      rw [pilotMarkedGateCap73Band15]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 15 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 16 at withinRight
      rw [pilotMarkedEdgeExact73_15] at withinLeft
      rw [pilotMarkedEdgeExact73_16] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band15 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3534095003 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3551218904 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 16⌋₊ = 289
      rw [pilotMarkedEdgeExact73_16]
      exact pilotMarkedPhysicalFloorCap73Edge16
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 17⌋₊ = 314
      rw [pilotMarkedEdgeExact73_17]
      exact pilotMarkedPhysicalFloorCap73Edge17
    · change 0 ≤ ((markedGateSample 73 3532907091 3512394316).positive : ℝ) -
        (markedGateSample 73 3532907091 3512394316).negative
      rw [pilotMarkedGateCap73Band16]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 16 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 17 at withinRight
      rw [pilotMarkedEdgeExact73_16] at withinLeft
      rw [pilotMarkedEdgeExact73_17] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band16 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3512394316 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3532907091 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 17⌋₊ = 314
      rw [pilotMarkedEdgeExact73_17]
      exact pilotMarkedPhysicalFloorCap73Edge17
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 18⌋₊ = 341
      rw [pilotMarkedEdgeExact73_18]
      exact pilotMarkedPhysicalFloorCap73Edge18
    · change 0 ≤ ((markedGateSample 73 3516037761 3496482246).positive : ℝ) -
        (markedGateSample 73 3516037761 3496482246).negative
      rw [pilotMarkedGateCap73Band17]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 17 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 18 at withinRight
      rw [pilotMarkedEdgeExact73_17] at withinLeft
      rw [pilotMarkedEdgeExact73_18] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band17 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3496482246 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3516037761 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 18⌋₊ = 341
      rw [pilotMarkedEdgeExact73_18]
      exact pilotMarkedPhysicalFloorCap73Edge18
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 19⌋₊ = 370
      rw [pilotMarkedEdgeExact73_19]
      exact pilotMarkedPhysicalFloorCap73Edge19
    · change 0 ≤ ((markedGateSample 73 3496662786 3478115044).positive : ℝ) -
        (markedGateSample 73 3496662786 3478115044).negative
      rw [pilotMarkedGateCap73Band18]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 18 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 19 at withinRight
      rw [pilotMarkedEdgeExact73_18] at withinLeft
      rw [pilotMarkedEdgeExact73_19] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band18 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3478115044 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3496662786 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 19⌋₊ = 370
      rw [pilotMarkedEdgeExact73_19]
      exact pilotMarkedPhysicalFloorCap73Edge19
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 20⌋₊ = 402
      rw [pilotMarkedEdgeExact73_20]
      exact pilotMarkedPhysicalFloorCap73Edge20
    · change 0 ≤ ((markedGateSample 73 3481180969 3459032645).positive : ℝ) -
        (markedGateSample 73 3481180969 3459032645).negative
      rw [pilotMarkedGateCap73Band19]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 19 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 20 at withinRight
      rw [pilotMarkedEdgeExact73_19] at withinLeft
      rw [pilotMarkedEdgeExact73_20] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band19 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3459032645 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3481180969 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 20⌋₊ = 402
      rw [pilotMarkedEdgeExact73_20]
      exact pilotMarkedPhysicalFloorCap73Edge20
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 21⌋₊ = 437
      rw [pilotMarkedEdgeExact73_21]
      exact pilotMarkedPhysicalFloorCap73Edge21
    · change 0 ≤ ((markedGateSample 73 3461438793 3442496720).positive : ℝ) -
        (markedGateSample 73 3461438793 3442496720).negative
      rw [pilotMarkedGateCap73Band20]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 20 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 21 at withinRight
      rw [pilotMarkedEdgeExact73_20] at withinLeft
      rw [pilotMarkedEdgeExact73_21] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band20 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3442496720 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3461438793 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 21⌋₊ = 437
      rw [pilotMarkedEdgeExact73_21]
      exact pilotMarkedPhysicalFloorCap73Edge21
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 22⌋₊ = 474
      rw [pilotMarkedEdgeExact73_22]
      exact pilotMarkedPhysicalFloorCap73Edge22
    · change 0 ≤ ((markedGateSample 73 3446271821 3426215968).positive : ℝ) -
        (markedGateSample 73 3446271821 3426215968).negative
      rw [pilotMarkedGateCap73Band21]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 21 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 22 at withinRight
      rw [pilotMarkedEdgeExact73_21] at withinLeft
      rw [pilotMarkedEdgeExact73_22] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band21 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3426215968 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3446271821 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 22⌋₊ = 474
      rw [pilotMarkedEdgeExact73_22]
      exact pilotMarkedPhysicalFloorCap73Edge22
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 23⌋₊ = 515
      rw [pilotMarkedEdgeExact73_23]
      exact pilotMarkedPhysicalFloorCap73Edge23
    · change 0 ≤ ((markedGateSample 73 3427587188 3407667883).positive : ℝ) -
        (markedGateSample 73 3427587188 3407667883).negative
      rw [pilotMarkedGateCap73Band22]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 22 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 23 at withinRight
      rw [pilotMarkedEdgeExact73_22] at withinLeft
      rw [pilotMarkedEdgeExact73_23] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band22 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3407667883 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3427587188 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 23⌋₊ = 515
      rw [pilotMarkedEdgeExact73_23]
      exact pilotMarkedPhysicalFloorCap73Edge23
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 24⌋₊ = 559
      rw [pilotMarkedEdgeExact73_24]
      exact pilotMarkedPhysicalFloorCap73Edge24
    · change 0 ≤ ((markedGateSample 73 3409577879 3388258617).positive : ℝ) -
        (markedGateSample 73 3409577879 3388258617).negative
      rw [pilotMarkedGateCap73Band23]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 23 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 24 at withinRight
      rw [pilotMarkedEdgeExact73_23] at withinLeft
      rw [pilotMarkedEdgeExact73_24] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band23 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3388258617 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3409577879 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 24⌋₊ = 559
      rw [pilotMarkedEdgeExact73_24]
      exact pilotMarkedPhysicalFloorCap73Edge24
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 25⌋₊ = 607
      rw [pilotMarkedEdgeExact73_25]
      exact pilotMarkedPhysicalFloorCap73Edge25
    · change 0 ≤ ((markedGateSample 73 3392965583 3369743960).positive : ℝ) -
        (markedGateSample 73 3392965583 3369743960).negative
      rw [pilotMarkedGateCap73Band24]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 24 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 25 at withinRight
      rw [pilotMarkedEdgeExact73_24] at withinLeft
      rw [pilotMarkedEdgeExact73_25] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band24 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3369743960 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3392965583 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 25⌋₊ = 607
      rw [pilotMarkedEdgeExact73_25]
      exact pilotMarkedPhysicalFloorCap73Edge25
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 26⌋₊ = 659
      rw [pilotMarkedEdgeExact73_26]
      exact pilotMarkedPhysicalFloorCap73Edge26
    · change 0 ≤ ((markedGateSample 73 3374734319 3352041022).positive : ℝ) -
        (markedGateSample 73 3374734319 3352041022).negative
      rw [pilotMarkedGateCap73Band25]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 25 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 26 at withinRight
      rw [pilotMarkedEdgeExact73_25] at withinLeft
      rw [pilotMarkedEdgeExact73_26] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band25 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3352041022 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3374734319 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 26⌋₊ = 659
      rw [pilotMarkedEdgeExact73_26]
      exact pilotMarkedPhysicalFloorCap73Edge26
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 27⌋₊ = 716
      rw [pilotMarkedEdgeExact73_27]
      exact pilotMarkedPhysicalFloorCap73Edge27
    · change 0 ≤ ((markedGateSample 73 3358580708 3336290000).positive : ℝ) -
        (markedGateSample 73 3358580708 3336290000).negative
      rw [pilotMarkedGateCap73Band26]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 26 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 27 at withinRight
      rw [pilotMarkedEdgeExact73_26] at withinLeft
      rw [pilotMarkedEdgeExact73_27] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band26 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3336290000 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3358580708 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 27⌋₊ = 716
      rw [pilotMarkedEdgeExact73_27]
      exact pilotMarkedPhysicalFloorCap73Edge27
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 28⌋₊ = 777
      rw [pilotMarkedEdgeExact73_28]
      exact pilotMarkedPhysicalFloorCap73Edge28
    · change 0 ≤ ((markedGateSample 73 3340558955 3317676276).positive : ℝ) -
        (markedGateSample 73 3340558955 3317676276).negative
      rw [pilotMarkedGateCap73Band27]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 27 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 28 at withinRight
      rw [pilotMarkedEdgeExact73_27] at withinLeft
      rw [pilotMarkedEdgeExact73_28] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band27 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3317676276 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3340558955 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 28⌋₊ = 777
      rw [pilotMarkedEdgeExact73_28]
      exact pilotMarkedPhysicalFloorCap73Edge28
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 29⌋₊ = 844
      rw [pilotMarkedEdgeExact73_29]
      exact pilotMarkedPhysicalFloorCap73Edge29
    · change 0 ≤ ((markedGateSample 73 3321196005 3300030000).positive : ℝ) -
        (markedGateSample 73 3321196005 3300030000).negative
      rw [pilotMarkedGateCap73Band28]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 28 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 29 at withinRight
      rw [pilotMarkedEdgeExact73_28] at withinLeft
      rw [pilotMarkedEdgeExact73_29] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band28 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3300030000 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3321196005 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 29⌋₊ = 844
      rw [pilotMarkedEdgeExact73_29]
      exact pilotMarkedPhysicalFloorCap73Edge29
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 30⌋₊ = 916
      rw [pilotMarkedEdgeExact73_30]
      exact pilotMarkedPhysicalFloorCap73Edge30
    · change 0 ≤ ((markedGateSample 73 3303940530 3282297459).positive : ℝ) -
        (markedGateSample 73 3303940530 3282297459).negative
      rw [pilotMarkedGateCap73Band29]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 29 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 30 at withinRight
      rw [pilotMarkedEdgeExact73_29] at withinLeft
      rw [pilotMarkedEdgeExact73_30] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band29 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3282297459 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3303940530 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 30⌋₊ = 916
      rw [pilotMarkedEdgeExact73_30]
      exact pilotMarkedPhysicalFloorCap73Edge30
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 31⌋₊ = 995
      rw [pilotMarkedEdgeExact73_31]
      exact pilotMarkedPhysicalFloorCap73Edge31
    · change 0 ≤ ((markedGateSample 73 3287971691 3264168741).positive : ℝ) -
        (markedGateSample 73 3287971691 3264168741).negative
      rw [pilotMarkedGateCap73Band30]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 30 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 31 at withinRight
      rw [pilotMarkedEdgeExact73_30] at withinLeft
      rw [pilotMarkedEdgeExact73_31] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band30 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3264168741 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3287971691 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 31⌋₊ = 995
      rw [pilotMarkedEdgeExact73_31]
      exact pilotMarkedPhysicalFloorCap73Edge31
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 32⌋₊ = 1080
      rw [pilotMarkedEdgeExact73_32]
      exact pilotMarkedPhysicalFloorCap73Edge32
    · change 0 ≤ ((markedGateSample 73 3270516227 3247850762).positive : ℝ) -
        (markedGateSample 73 3270516227 3247850762).negative
      rw [pilotMarkedGateCap73Band31]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 31 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 32 at withinRight
      rw [pilotMarkedEdgeExact73_31] at withinLeft
      rw [pilotMarkedEdgeExact73_32] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band31 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3247850762 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3270516227 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 32⌋₊ = 1080
      rw [pilotMarkedEdgeExact73_32]
      exact pilotMarkedPhysicalFloorCap73Edge32
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 33⌋₊ = 1173
      rw [pilotMarkedEdgeExact73_33]
      exact pilotMarkedPhysicalFloorCap73Edge33
    · change 0 ≤ ((markedGateSample 73 3251997668 3228222407).positive : ℝ) -
        (markedGateSample 73 3251997668 3228222407).negative
      rw [pilotMarkedGateCap73Band32]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 32 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 33 at withinRight
      rw [pilotMarkedEdgeExact73_32] at withinLeft
      rw [pilotMarkedEdgeExact73_33] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band32 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3228222407 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3251997668 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 33⌋₊ = 1173
      rw [pilotMarkedEdgeExact73_33]
      exact pilotMarkedPhysicalFloorCap73Edge33
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 34⌋₊ = 1274
      rw [pilotMarkedEdgeExact73_34]
      exact pilotMarkedPhysicalFloorCap73Edge34
    · change 0 ≤ ((markedGateSample 73 3234226095 3212616189).positive : ℝ) -
        (markedGateSample 73 3234226095 3212616189).negative
      rw [pilotMarkedGateCap73Band33]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 33 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 34 at withinRight
      rw [pilotMarkedEdgeExact73_33] at withinLeft
      rw [pilotMarkedEdgeExact73_34] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band33 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3212616189 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3234226095 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 34⌋₊ = 1274
      rw [pilotMarkedEdgeExact73_34]
      exact pilotMarkedPhysicalFloorCap73Edge34
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 35⌋₊ = 1383
      rw [pilotMarkedEdgeExact73_35]
      exact pilotMarkedPhysicalFloorCap73Edge35
    · change 0 ≤ ((markedGateSample 73 3217480426 3192695853).positive : ℝ) -
        (markedGateSample 73 3217480426 3192695853).negative
      rw [pilotMarkedGateCap73Band34]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 34 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 35 at withinRight
      rw [pilotMarkedEdgeExact73_34] at withinLeft
      rw [pilotMarkedEdgeExact73_35] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band34 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3192695853 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3217480426 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 35⌋₊ = 1383
      rw [pilotMarkedEdgeExact73_35]
      exact pilotMarkedPhysicalFloorCap73Edge35
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 36⌋₊ = 1502
      rw [pilotMarkedEdgeExact73_36]
      exact pilotMarkedPhysicalFloorCap73Edge36
    · change 0 ≤ ((markedGateSample 73 3197929511 3175036937).positive : ℝ) -
        (markedGateSample 73 3197929511 3175036937).negative
      rw [pilotMarkedGateCap73Band35]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 35 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 36 at withinRight
      rw [pilotMarkedEdgeExact73_35] at withinLeft
      rw [pilotMarkedEdgeExact73_36] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band35 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3175036937 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3197929511 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 36⌋₊ = 1502
      rw [pilotMarkedEdgeExact73_36]
      exact pilotMarkedPhysicalFloorCap73Edge36
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 37⌋₊ = 1630
      rw [pilotMarkedEdgeExact73_37]
      exact pilotMarkedPhysicalFloorCap73Edge37
    · change 0 ≤ ((markedGateSample 73 3181427692 3157388949).positive : ℝ) -
        (markedGateSample 73 3181427692 3157388949).negative
      rw [pilotMarkedGateCap73Band36]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 36 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 37 at withinRight
      rw [pilotMarkedEdgeExact73_36] at withinLeft
      rw [pilotMarkedEdgeExact73_37] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band36 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3157388949 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3181427692 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 37⌋₊ = 1630
      rw [pilotMarkedEdgeExact73_37]
      exact pilotMarkedPhysicalFloorCap73Edge37
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 38⌋₊ = 1770
      rw [pilotMarkedEdgeExact73_38]
      exact pilotMarkedPhysicalFloorCap73Edge38
    · change 0 ≤ ((markedGateSample 73 3164266001 3140587821).positive : ℝ) -
        (markedGateSample 73 3164266001 3140587821).negative
      rw [pilotMarkedGateCap73Band37]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 37 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 38 at withinRight
      rw [pilotMarkedEdgeExact73_37] at withinLeft
      rw [pilotMarkedEdgeExact73_38] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band37 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3140587821 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3164266001 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 38⌋₊ = 1770
      rw [pilotMarkedEdgeExact73_38]
      exact pilotMarkedPhysicalFloorCap73Edge38
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 39⌋₊ = 1922
      rw [pilotMarkedEdgeExact73_39]
      exact pilotMarkedPhysicalFloorCap73Edge39
    · change 0 ≤ ((markedGateSample 73 3146682703 3122511744).positive : ℝ) -
        (markedGateSample 73 3146682703 3122511744).negative
      rw [pilotMarkedGateCap73Band38]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 38 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 39 at withinRight
      rw [pilotMarkedEdgeExact73_38] at withinLeft
      rw [pilotMarkedEdgeExact73_39] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band38 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3122511744 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3146682703 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 39⌋₊ = 1922
      rw [pilotMarkedEdgeExact73_39]
      exact pilotMarkedPhysicalFloorCap73Edge39
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 40⌋₊ = 2087
      rw [pilotMarkedEdgeExact73_40]
      exact pilotMarkedPhysicalFloorCap73Edge40
    · change 0 ≤ ((markedGateSample 73 3128874378 3103762027).positive : ℝ) -
        (markedGateSample 73 3128874378 3103762027).negative
      rw [pilotMarkedGateCap73Band39]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 39 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 40 at withinRight
      rw [pilotMarkedEdgeExact73_39] at withinLeft
      rw [pilotMarkedEdgeExact73_40] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band39 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3103762027 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3128874378 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 40⌋₊ = 2087
      rw [pilotMarkedEdgeExact73_40]
      exact pilotMarkedPhysicalFloorCap73Edge40
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 41⌋₊ = 2266
      rw [pilotMarkedEdgeExact73_41]
      exact pilotMarkedPhysicalFloorCap73Edge41
    · change 0 ≤ ((markedGateSample 73 3112022550 3087469342).positive : ℝ) -
        (markedGateSample 73 3112022550 3087469342).negative
      rw [pilotMarkedGateCap73Band40]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 40 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 41 at withinRight
      rw [pilotMarkedEdgeExact73_40] at withinLeft
      rw [pilotMarkedEdgeExact73_41] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band40 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3087469342 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3112022550 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 41⌋₊ = 2266
      rw [pilotMarkedEdgeExact73_41]
      exact pilotMarkedPhysicalFloorCap73Edge41
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 42⌋₊ = 2460
      rw [pilotMarkedEdgeExact73_42]
      exact pilotMarkedPhysicalFloorCap73Edge42
    · change 0 ≤ ((markedGateSample 73 3094501254 3068434192).positive : ℝ) -
        (markedGateSample 73 3094501254 3068434192).negative
      rw [pilotMarkedGateCap73Band41]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 41 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 42 at withinRight
      rw [pilotMarkedEdgeExact73_41] at withinLeft
      rw [pilotMarkedEdgeExact73_42] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band41 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3068434192 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3094501254 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 42⌋₊ = 2460
      rw [pilotMarkedEdgeExact73_42]
      exact pilotMarkedPhysicalFloorCap73Edge42
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 43⌋₊ = 2671
      rw [pilotMarkedEdgeExact73_43]
      exact pilotMarkedPhysicalFloorCap73Edge43
    · change 0 ≤ ((markedGateSample 73 3076385662 3050622827).positive : ℝ) -
        (markedGateSample 73 3076385662 3050622827).negative
      rw [pilotMarkedGateCap73Band42]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 42 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 43 at withinRight
      rw [pilotMarkedEdgeExact73_42] at withinLeft
      rw [pilotMarkedEdgeExact73_43] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band42 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3050622827 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3076385662 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 43⌋₊ = 2671
      rw [pilotMarkedEdgeExact73_43]
      exact pilotMarkedPhysicalFloorCap73Edge43
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 44⌋₊ = 2900
      rw [pilotMarkedEdgeExact73_44]
      exact pilotMarkedPhysicalFloorCap73Edge44
    · change 0 ≤ ((markedGateSample 73 3058881071 3033129227).positive : ℝ) -
        (markedGateSample 73 3058881071 3033129227).negative
      rw [pilotMarkedGateCap73Band43]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 43 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 44 at withinRight
      rw [pilotMarkedEdgeExact73_43] at withinLeft
      rw [pilotMarkedEdgeExact73_44] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band43 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3033129227 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3058881071 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 44⌋₊ = 2900
      rw [pilotMarkedEdgeExact73_44]
      exact pilotMarkedPhysicalFloorCap73Edge44
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 45⌋₊ = 3149
      rw [pilotMarkedEdgeExact73_45]
      exact pilotMarkedPhysicalFloorCap73Edge45
    · change 0 ≤ ((markedGateSample 73 3041514900 3015987032).positive : ℝ) -
        (markedGateSample 73 3041514900 3015987032).negative
      rw [pilotMarkedGateCap73Band44]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 44 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 45 at withinRight
      rw [pilotMarkedEdgeExact73_44] at withinLeft
      rw [pilotMarkedEdgeExact73_45] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band44 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (3015987032 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3041514900 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 45⌋₊ = 3149
      rw [pilotMarkedEdgeExact73_45]
      exact pilotMarkedPhysicalFloorCap73Edge45
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 46⌋₊ = 3419
      rw [pilotMarkedEdgeExact73_46]
      exact pilotMarkedPhysicalFloorCap73Edge46
    · change 0 ≤ ((markedGateSample 73 3023135586 2997825339).positive : ℝ) -
        (markedGateSample 73 3023135586 2997825339).negative
      rw [pilotMarkedGateCap73Band45]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 45 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 46 at withinRight
      rw [pilotMarkedEdgeExact73_45] at withinLeft
      rw [pilotMarkedEdgeExact73_46] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band45 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2997825339 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3023135586 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 46⌋₊ = 3419
      rw [pilotMarkedEdgeExact73_46]
      exact pilotMarkedPhysicalFloorCap73Edge46
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 47⌋₊ = 3712
      rw [pilotMarkedEdgeExact73_47]
      exact pilotMarkedPhysicalFloorCap73Edge47
    · change 0 ≤ ((markedGateSample 73 3005583932 2979912216).positive : ℝ) -
        (markedGateSample 73 3005583932 2979912216).negative
      rw [pilotMarkedGateCap73Band46]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 46 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 47 at withinRight
      rw [pilotMarkedEdgeExact73_46] at withinLeft
      rw [pilotMarkedEdgeExact73_47] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band46 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2979912216 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (3005583932 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 47⌋₊ = 3712
      rw [pilotMarkedEdgeExact73_47]
      exact pilotMarkedPhysicalFloorCap73Edge47
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 48⌋₊ = 4031
      rw [pilotMarkedEdgeExact73_48]
      exact pilotMarkedPhysicalFloorCap73Edge48
    · change 0 ≤ ((markedGateSample 73 2988437949 2962195356).positive : ℝ) -
        (markedGateSample 73 2988437949 2962195356).negative
      rw [pilotMarkedGateCap73Band47]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 47 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 48 at withinRight
      rw [pilotMarkedEdgeExact73_47] at withinLeft
      rw [pilotMarkedEdgeExact73_48] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band47 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2962195356 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2988437949 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 48⌋₊ = 4031
      rw [pilotMarkedEdgeExact73_48]
      exact pilotMarkedPhysicalFloorCap73Edge48
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 49⌋₊ = 4376
      rw [pilotMarkedEdgeExact73_49]
      exact pilotMarkedPhysicalFloorCap73Edge49
    · change 0 ≤ ((markedGateSample 73 2970221724 2944442267).positive : ℝ) -
        (markedGateSample 73 2970221724 2944442267).negative
      rw [pilotMarkedGateCap73Band48]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 48 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 49 at withinRight
      rw [pilotMarkedEdgeExact73_48] at withinLeft
      rw [pilotMarkedEdgeExact73_49] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band48 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2944442267 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2970221724 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 49⌋₊ = 4376
      rw [pilotMarkedEdgeExact73_49]
      exact pilotMarkedPhysicalFloorCap73Edge49
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 50⌋₊ = 4752
      rw [pilotMarkedEdgeExact73_50]
      exact pilotMarkedPhysicalFloorCap73Edge50
    · change 0 ≤ ((markedGateSample 73 2952847168 2926586172).positive : ℝ) -
        (markedGateSample 73 2952847168 2926586172).negative
      rw [pilotMarkedGateCap73Band49]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 49 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 50 at withinRight
      rw [pilotMarkedEdgeExact73_49] at withinLeft
      rw [pilotMarkedEdgeExact73_50] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band49 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2926586172 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2952847168 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 50⌋₊ = 4752
      rw [pilotMarkedEdgeExact73_50]
      exact pilotMarkedPhysicalFloorCap73Edge50
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 51⌋₊ = 5159
      rw [pilotMarkedEdgeExact73_51]
      exact pilotMarkedPhysicalFloorCap73Edge51
    · change 0 ≤ ((markedGateSample 73 2935602563 2909092322).positive : ℝ) -
        (markedGateSample 73 2935602563 2909092322).negative
      rw [pilotMarkedGateCap73Band50]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 50 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 51 at withinRight
      rw [pilotMarkedEdgeExact73_50] at withinLeft
      rw [pilotMarkedEdgeExact73_51] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band50 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2909092322 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2935602563 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 51⌋₊ = 5159
      rw [pilotMarkedEdgeExact73_51]
      exact pilotMarkedPhysicalFloorCap73Edge51
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 52⌋₊ = 5602
      rw [pilotMarkedEdgeExact73_52]
      exact pilotMarkedPhysicalFloorCap73Edge52
    · change 0 ≤ ((markedGateSample 73 2917977817 2891521981).positive : ℝ) -
        (markedGateSample 73 2917977817 2891521981).negative
      rw [pilotMarkedGateCap73Band51]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 51 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 52 at withinRight
      rw [pilotMarkedEdgeExact73_51] at withinLeft
      rw [pilotMarkedEdgeExact73_52] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band51 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2891521981 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2917977817 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 52⌋₊ = 5602
      rw [pilotMarkedEdgeExact73_52]
      exact pilotMarkedPhysicalFloorCap73Edge52
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 53⌋₊ = 6082
      rw [pilotMarkedEdgeExact73_53]
      exact pilotMarkedPhysicalFloorCap73Edge53
    · change 0 ≤ ((markedGateSample 73 2899856309 2873498710).positive : ℝ) -
        (markedGateSample 73 2899856309 2873498710).negative
      rw [pilotMarkedGateCap73Band52]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 52 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 53 at withinRight
      rw [pilotMarkedEdgeExact73_52] at withinLeft
      rw [pilotMarkedEdgeExact73_53] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band52 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2873498710 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2899856309 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 53⌋₊ = 6082
      rw [pilotMarkedEdgeExact73_53]
      exact pilotMarkedPhysicalFloorCap73Edge53
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 54⌋₊ = 6604
      rw [pilotMarkedEdgeExact73_54]
      exact pilotMarkedPhysicalFloorCap73Edge54
    · change 0 ≤ ((markedGateSample 73 2882796413 2855820934).positive : ℝ) -
        (markedGateSample 73 2882796413 2855820934).negative
      rw [pilotMarkedGateCap73Band53]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 53 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 54 at withinRight
      rw [pilotMarkedEdgeExact73_53] at withinLeft
      rw [pilotMarkedEdgeExact73_54] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band53 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2855820934 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2882796413 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 54⌋₊ = 6604
      rw [pilotMarkedEdgeExact73_54]
      exact pilotMarkedPhysicalFloorCap73Edge54
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 55⌋₊ = 7170
      rw [pilotMarkedEdgeExact73_55]
      exact pilotMarkedPhysicalFloorCap73Edge55
    · change 0 ≤ ((markedGateSample 73 2865302128 2838277926).positive : ℝ) -
        (markedGateSample 73 2865302128 2838277926).negative
      rw [pilotMarkedGateCap73Band54]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 54 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 55 at withinRight
      rw [pilotMarkedEdgeExact73_54] at withinLeft
      rw [pilotMarkedEdgeExact73_55] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band54 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2838277926 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2865302128 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 55⌋₊ = 7170
      rw [pilotMarkedEdgeExact73_55]
      exact pilotMarkedPhysicalFloorCap73Edge55
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 56⌋₊ = 7785
      rw [pilotMarkedEdgeExact73_56]
      exact pilotMarkedPhysicalFloorCap73Edge56
    · change 0 ≤ ((markedGateSample 73 2847570871 2820943627).positive : ℝ) -
        (markedGateSample 73 2847570871 2820943627).negative
      rw [pilotMarkedGateCap73Band55]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 55 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 56 at withinRight
      rw [pilotMarkedEdgeExact73_55] at withinLeft
      rw [pilotMarkedEdgeExact73_56] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band55 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2820943627 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2847570871 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 56⌋₊ = 7785
      rw [pilotMarkedEdgeExact73_56]
      exact pilotMarkedPhysicalFloorCap73Edge56
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 57⌋₊ = 8453
      rw [pilotMarkedEdgeExact73_57]
      exact pilotMarkedPhysicalFloorCap73Edge57
    · change 0 ≤ ((markedGateSample 73 2830036906 2802645568).positive : ℝ) -
        (markedGateSample 73 2830036906 2802645568).negative
      rw [pilotMarkedGateCap73Band56]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 56 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 57 at withinRight
      rw [pilotMarkedEdgeExact73_56] at withinLeft
      rw [pilotMarkedEdgeExact73_57] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band56 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2802645568 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2830036906 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 57⌋₊ = 8453
      rw [pilotMarkedEdgeExact73_57]
      exact pilotMarkedPhysicalFloorCap73Edge57
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 58⌋₊ = 9177
      rw [pilotMarkedEdgeExact73_58]
      exact pilotMarkedPhysicalFloorCap73Edge58
    · change 0 ≤ ((markedGateSample 73 2812304983 2784886998).positive : ℝ) -
        (markedGateSample 73 2812304983 2784886998).negative
      rw [pilotMarkedGateCap73Band57]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 57 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 58 at withinRight
      rw [pilotMarkedEdgeExact73_57] at withinLeft
      rw [pilotMarkedEdgeExact73_58] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band57 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2784886998 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2812304983 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 58⌋₊ = 9177
      rw [pilotMarkedEdgeExact73_58]
      exact pilotMarkedPhysicalFloorCap73Edge58
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 59⌋₊ = 9964
      rw [pilotMarkedEdgeExact73_59]
      exact pilotMarkedPhysicalFloorCap73Edge59
    · change 0 ≤ ((markedGateSample 73 2794805784 2767396656).positive : ℝ) -
        (markedGateSample 73 2794805784 2767396656).negative
      rw [pilotMarkedGateCap73Band58]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 58 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 59 at withinRight
      rw [pilotMarkedEdgeExact73_58] at withinLeft
      rw [pilotMarkedEdgeExact73_59] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band58 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2767396656 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2794805784 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 59⌋₊ = 9964
      rw [pilotMarkedEdgeExact73_59]
      exact pilotMarkedPhysicalFloorCap73Edge59
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 60⌋₊ = 10819
      rw [pilotMarkedEdgeExact73_60]
      exact pilotMarkedPhysicalFloorCap73Edge60
    · change 0 ≤ ((markedGateSample 73 2777204861 2749739647).positive : ℝ) -
        (markedGateSample 73 2777204861 2749739647).negative
      rw [pilotMarkedGateCap73Band59]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 59 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 60 at withinRight
      rw [pilotMarkedEdgeExact73_59] at withinLeft
      rw [pilotMarkedEdgeExact73_60] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band59 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2749739647 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2777204861 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 60⌋₊ = 10819
      rw [pilotMarkedEdgeExact73_60]
      exact pilotMarkedPhysicalFloorCap73Edge60
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 61⌋₊ = 11747
      rw [pilotMarkedEdgeExact73_61]
      exact pilotMarkedPhysicalFloorCap73Edge61
    · change 0 ≤ ((markedGateSample 73 2759391971 2731690157).positive : ℝ) -
        (markedGateSample 73 2759391971 2731690157).negative
      rw [pilotMarkedGateCap73Band60]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 60 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 61 at withinRight
      rw [pilotMarkedEdgeExact73_60] at withinLeft
      rw [pilotMarkedEdgeExact73_61] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band60 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2731690157 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2759391971 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 61⌋₊ = 11747
      rw [pilotMarkedEdgeExact73_61]
      exact pilotMarkedPhysicalFloorCap73Edge61
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 62⌋₊ = 12754
      rw [pilotMarkedEdgeExact73_62]
      exact pilotMarkedPhysicalFloorCap73Edge62
    · change 0 ≤ ((markedGateSample 73 2741449806 2714088438).positive : ℝ) -
        (markedGateSample 73 2741449806 2714088438).negative
      rw [pilotMarkedGateCap73Band61]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 61 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 62 at withinRight
      rw [pilotMarkedEdgeExact73_61] at withinLeft
      rw [pilotMarkedEdgeExact73_62] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band61 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2714088438 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2741449806 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 62⌋₊ = 12754
      rw [pilotMarkedEdgeExact73_62]
      exact pilotMarkedPhysicalFloorCap73Edge62
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 63⌋₊ = 13848
      rw [pilotMarkedEdgeExact73_63]
      exact pilotMarkedPhysicalFloorCap73Edge63
    · change 0 ≤ ((markedGateSample 73 2724322816 2696286779).positive : ℝ) -
        (markedGateSample 73 2724322816 2696286779).negative
      rw [pilotMarkedGateCap73Band62]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 62 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 63 at withinRight
      rw [pilotMarkedEdgeExact73_62] at withinLeft
      rw [pilotMarkedEdgeExact73_63] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band62 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2696286779 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2724322816 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 63⌋₊ = 13848
      rw [pilotMarkedEdgeExact73_63]
      exact pilotMarkedPhysicalFloorCap73Edge63
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 64⌋₊ = 15035
      rw [pilotMarkedEdgeExact73_64]
      exact pilotMarkedPhysicalFloorCap73Edge64
    · change 0 ≤ ((markedGateSample 73 2706569506 2678522503).positive : ℝ) -
        (markedGateSample 73 2706569506 2678522503).negative
      rw [pilotMarkedGateCap73Band63]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 63 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 64 at withinRight
      rw [pilotMarkedEdgeExact73_63] at withinLeft
      rw [pilotMarkedEdgeExact73_64] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band63 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2678522503 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2706569506 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 64⌋₊ = 15035
      rw [pilotMarkedEdgeExact73_64]
      exact pilotMarkedPhysicalFloorCap73Edge64
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 65⌋₊ = 16325
      rw [pilotMarkedEdgeExact73_65]
      exact pilotMarkedPhysicalFloorCap73Edge65
    · change 0 ≤ ((markedGateSample 73 2688861671 2660815129).positive : ℝ) -
        (markedGateSample 73 2688861671 2660815129).negative
      rw [pilotMarkedGateCap73Band64]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 64 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 65 at withinRight
      rw [pilotMarkedEdgeExact73_64] at withinLeft
      rw [pilotMarkedEdgeExact73_65] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band64 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2660815129 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2688861671 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 65⌋₊ = 16325
      rw [pilotMarkedEdgeExact73_65]
      exact pilotMarkedPhysicalFloorCap73Edge65
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 66⌋₊ = 17724
      rw [pilotMarkedEdgeExact73_66]
      exact pilotMarkedPhysicalFloorCap73Edge66
    · change 0 ≤ ((markedGateSample 73 2671374999 2643160863).positive : ℝ) -
        (markedGateSample 73 2671374999 2643160863).negative
      rw [pilotMarkedGateCap73Band65]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 65 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 66 at withinRight
      rw [pilotMarkedEdgeExact73_65] at withinLeft
      rw [pilotMarkedEdgeExact73_66] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band65 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2643160863 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2671374999 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 66⌋₊ = 17724
      rw [pilotMarkedEdgeExact73_66]
      exact pilotMarkedPhysicalFloorCap73Edge66
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 67⌋₊ = 19244
      rw [pilotMarkedEdgeExact73_67]
      exact pilotMarkedPhysicalFloorCap73Edge67
    · change 0 ≤ ((markedGateSample 73 2653801801 2625384280).positive : ℝ) -
        (markedGateSample 73 2653801801 2625384280).negative
      rw [pilotMarkedGateCap73Band66]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 66 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 67 at withinRight
      rw [pilotMarkedEdgeExact73_66] at withinLeft
      rw [pilotMarkedEdgeExact73_67] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band66 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2625384280 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2653801801 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 67⌋₊ = 19244
      rw [pilotMarkedEdgeExact73_67]
      exact pilotMarkedPhysicalFloorCap73Edge67
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 68⌋₊ = 20895
      rw [pilotMarkedEdgeExact73_68]
      exact pilotMarkedPhysicalFloorCap73Edge68
    · change 0 ≤ ((markedGateSample 73 2636176476 2607660513).positive : ℝ) -
        (markedGateSample 73 2636176476 2607660513).negative
      rw [pilotMarkedGateCap73Band67]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 67 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 68 at withinRight
      rw [pilotMarkedEdgeExact73_67] at withinLeft
      rw [pilotMarkedEdgeExact73_68] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band67 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2607660513 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2636176476 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 68⌋₊ = 20895
      rw [pilotMarkedEdgeExact73_68]
      exact pilotMarkedPhysicalFloorCap73Edge68
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 69⌋₊ = 22686
      rw [pilotMarkedEdgeExact73_69]
      exact pilotMarkedPhysicalFloorCap73Edge69
    · change 0 ≤ ((markedGateSample 73 2618574912 2589932228).positive : ℝ) -
        (markedGateSample 73 2618574912 2589932228).negative
      rw [pilotMarkedGateCap73Band68]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 68 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 69 at withinRight
      rw [pilotMarkedEdgeExact73_68] at withinLeft
      rw [pilotMarkedEdgeExact73_69] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band68 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2589932228 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2618574912 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 69⌋₊ = 22686
      rw [pilotMarkedEdgeExact73_69]
      exact pilotMarkedPhysicalFloorCap73Edge69
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 70⌋₊ = 24632
      rw [pilotMarkedEdgeExact73_70]
      exact pilotMarkedPhysicalFloorCap73Edge70
    · change 0 ≤ ((markedGateSample 73 2600927009 2572149237).positive : ℝ) -
        (markedGateSample 73 2600927009 2572149237).negative
      rw [pilotMarkedGateCap73Band69]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 69 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 70 at withinRight
      rw [pilotMarkedEdgeExact73_69] at withinLeft
      rw [pilotMarkedEdgeExact73_70] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band69 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2572149237 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2600927009 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 70⌋₊ = 24632
      rw [pilotMarkedEdgeExact73_70]
      exact pilotMarkedPhysicalFloorCap73Edge70
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 71⌋₊ = 26744
      rw [pilotMarkedEdgeExact73_71]
      exact pilotMarkedPhysicalFloorCap73Edge71
    · change 0 ≤ ((markedGateSample 73 2583105373 2554479075).positive : ℝ) -
        (markedGateSample 73 2583105373 2554479075).negative
      rw [pilotMarkedGateCap73Band70]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 70 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 71 at withinRight
      rw [pilotMarkedEdgeExact73_70] at withinLeft
      rw [pilotMarkedEdgeExact73_71] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band70 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2554479075 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2583105373 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 71⌋₊ = 26744
      rw [pilotMarkedEdgeExact73_71]
      exact pilotMarkedPhysicalFloorCap73Edge71
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 72⌋₊ = 29037
      rw [pilotMarkedEdgeExact73_72]
      exact pilotMarkedPhysicalFloorCap73Edge72
    · change 0 ≤ ((markedGateSample 73 2565593284 2536735215).positive : ℝ) -
        (markedGateSample 73 2565593284 2536735215).negative
      rw [pilotMarkedGateCap73Band71]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 71 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 72 at withinRight
      rw [pilotMarkedEdgeExact73_71] at withinLeft
      rw [pilotMarkedEdgeExact73_72] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band71 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2536735215 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2565593284 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 72⌋₊ = 29037
      rw [pilotMarkedEdgeExact73_72]
      exact pilotMarkedPhysicalFloorCap73Edge72
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 73⌋₊ = 31527
      rw [pilotMarkedEdgeExact73_73]
      exact pilotMarkedPhysicalFloorCap73Edge73
    · change 0 ≤ ((markedGateSample 73 2547925108 2519053981).positive : ℝ) -
        (markedGateSample 73 2547925108 2519053981).negative
      rw [pilotMarkedGateCap73Band72]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 72 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 73 at withinRight
      rw [pilotMarkedEdgeExact73_72] at withinLeft
      rw [pilotMarkedEdgeExact73_73] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band72 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2519053981 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2547925108 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 73⌋₊ = 31527
      rw [pilotMarkedEdgeExact73_73]
      exact pilotMarkedPhysicalFloorCap73Edge73
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 74⌋₊ = 34231
      rw [pilotMarkedEdgeExact73_74]
      exact pilotMarkedPhysicalFloorCap73Edge74
    · change 0 ≤ ((markedGateSample 73 2530431441 2501262772).positive : ℝ) -
        (markedGateSample 73 2530431441 2501262772).negative
      rw [pilotMarkedGateCap73Band73]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 73 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 74 at withinRight
      rw [pilotMarkedEdgeExact73_73] at withinLeft
      rw [pilotMarkedEdgeExact73_74] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band73 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2501262772 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2530431441 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 74⌋₊ = 34231
      rw [pilotMarkedEdgeExact73_74]
      exact pilotMarkedPhysicalFloorCap73Edge74
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 75⌋₊ = 37166
      rw [pilotMarkedEdgeExact73_75]
      exact pilotMarkedPhysicalFloorCap73Edge75
    · change 0 ≤ ((markedGateSample 73 2512689216 2483585767).positive : ℝ) -
        (markedGateSample 73 2512689216 2483585767).negative
      rw [pilotMarkedGateCap73Band74]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 74 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 75 at withinRight
      rw [pilotMarkedEdgeExact73_74] at withinLeft
      rw [pilotMarkedEdgeExact73_75] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band74 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2483585767 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2512689216 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 75⌋₊ = 37166
      rw [pilotMarkedEdgeExact73_75]
      exact pilotMarkedPhysicalFloorCap73Edge75
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 76⌋₊ = 40353
      rw [pilotMarkedEdgeExact73_76]
      exact pilotMarkedPhysicalFloorCap73Edge76
    · change 0 ≤ ((markedGateSample 73 2495171595 2465836429).positive : ℝ) -
        (markedGateSample 73 2495171595 2465836429).negative
      rw [pilotMarkedGateCap73Band75]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 75 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 76 at withinRight
      rw [pilotMarkedEdgeExact73_75] at withinLeft
      rw [pilotMarkedEdgeExact73_76] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band75 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2465836429 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2495171595 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 76⌋₊ = 40353
      rw [pilotMarkedEdgeExact73_76]
      exact pilotMarkedPhysicalFloorCap73Edge76
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 77⌋₊ = 43814
      rw [pilotMarkedEdgeExact73_77]
      exact pilotMarkedPhysicalFloorCap73Edge77
    · change 0 ≤ ((markedGateSample 73 2477550860 2448166718).positive : ℝ) -
        (markedGateSample 73 2477550860 2448166718).negative
      rw [pilotMarkedGateCap73Band76]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 76 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 77 at withinRight
      rw [pilotMarkedEdgeExact73_76] at withinLeft
      rw [pilotMarkedEdgeExact73_77] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band76 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2448166718 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2477550860 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 77⌋₊ = 43814
      rw [pilotMarkedEdgeExact73_77]
      exact pilotMarkedPhysicalFloorCap73Edge77
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 78⌋₊ = 47571
      rw [pilotMarkedEdgeExact73_78]
      exact pilotMarkedPhysicalFloorCap73Edge78
    · change 0 ≤ ((markedGateSample 73 2459749645 2430392727).positive : ℝ) -
        (markedGateSample 73 2459749645 2430392727).negative
      rw [pilotMarkedGateCap73Band77]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 77 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 78 at withinRight
      rw [pilotMarkedEdgeExact73_77] at withinLeft
      rw [pilotMarkedEdgeExact73_78] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band77 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2430392727 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2459749645 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 78⌋₊ = 47571
      rw [pilotMarkedEdgeExact73_78]
      exact pilotMarkedPhysicalFloorCap73Edge78
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 79⌋₊ = 51650
      rw [pilotMarkedEdgeExact73_79]
      exact pilotMarkedPhysicalFloorCap73Edge79
    · change 0 ≤ ((markedGateSample 73 2442267238 2412677710).positive : ℝ) -
        (markedGateSample 73 2442267238 2412677710).negative
      rw [pilotMarkedGateCap73Band78]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 78 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 79 at withinRight
      rw [pilotMarkedEdgeExact73_78] at withinLeft
      rw [pilotMarkedEdgeExact73_79] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band78 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2412677710 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2442267238 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 79⌋₊ = 51650
      rw [pilotMarkedEdgeExact73_79]
      exact pilotMarkedPhysicalFloorCap73Edge79
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 80⌋₊ = 56079
      rw [pilotMarkedEdgeExact73_80]
      exact pilotMarkedPhysicalFloorCap73Edge80
    · change 0 ≤ ((markedGateSample 73 2424647588 2395045670).positive : ℝ) -
        (markedGateSample 73 2424647588 2395045670).negative
      rw [pilotMarkedGateCap73Band79]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 79 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 80 at withinRight
      rw [pilotMarkedEdgeExact73_79] at withinLeft
      rw [pilotMarkedEdgeExact73_80] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band79 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2395045670 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2424647588 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 80⌋₊ = 56079
      rw [pilotMarkedEdgeExact73_80]
      exact pilotMarkedPhysicalFloorCap73Edge80
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 81⌋₊ = 60888
      rw [pilotMarkedEdgeExact73_81]
      exact pilotMarkedPhysicalFloorCap73Edge81
    · change 0 ≤ ((markedGateSample 73 2407048993 2377229169).positive : ℝ) -
        (markedGateSample 73 2407048993 2377229169).negative
      rw [pilotMarkedGateCap73Band80]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 80 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 81 at withinRight
      rw [pilotMarkedEdgeExact73_80] at withinLeft
      rw [pilotMarkedEdgeExact73_81] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band80 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2377229169 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2407048993 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 81⌋₊ = 60888
      rw [pilotMarkedEdgeExact73_81]
      exact pilotMarkedPhysicalFloorCap73Edge81
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 82⌋₊ = 66109
      rw [pilotMarkedEdgeExact73_82]
      exact pilotMarkedPhysicalFloorCap73Edge82
    · change 0 ≤ ((markedGateSample 73 2389424082 2359506746).positive : ℝ) -
        (markedGateSample 73 2389424082 2359506746).negative
      rw [pilotMarkedGateCap73Band81]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 81 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 82 at withinRight
      rw [pilotMarkedEdgeExact73_81] at withinLeft
      rw [pilotMarkedEdgeExact73_82] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band81 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2359506746 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2389424082 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 82⌋₊ = 66109
      rw [pilotMarkedEdgeExact73_82]
      exact pilotMarkedPhysicalFloorCap73Edge82
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 83⌋₊ = 71778
      rw [pilotMarkedEdgeExact73_83]
      exact pilotMarkedPhysicalFloorCap73Edge83
    · change 0 ≤ ((markedGateSample 73 2371709101 2341789926).positive : ℝ) -
        (markedGateSample 73 2371709101 2341789926).negative
      rw [pilotMarkedGateCap73Band82]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 82 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 83 at withinRight
      rw [pilotMarkedEdgeExact73_82] at withinLeft
      rw [pilotMarkedEdgeExact73_83] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band82 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2341789926 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2371709101 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 83⌋₊ = 71778
      rw [pilotMarkedEdgeExact73_83]
      exact pilotMarkedPhysicalFloorCap73Edge83
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 84⌋₊ = 77933
      rw [pilotMarkedEdgeExact73_84]
      exact pilotMarkedPhysicalFloorCap73Edge84
    · change 0 ≤ ((markedGateSample 73 2354138303 2324067464).positive : ℝ) -
        (markedGateSample 73 2354138303 2324067464).negative
      rw [pilotMarkedGateCap73Band83]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 83 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 84 at withinRight
      rw [pilotMarkedEdgeExact73_83] at withinLeft
      rw [pilotMarkedEdgeExact73_84] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band83 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2324067464 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2354138303 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 84⌋₊ = 77933
      rw [pilotMarkedEdgeExact73_84]
      exact pilotMarkedPhysicalFloorCap73Edge84
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 85⌋₊ = 84616
      rw [pilotMarkedEdgeExact73_85]
      exact pilotMarkedPhysicalFloorCap73Edge85
    · change 0 ≤ ((markedGateSample 73 2336493315 2306416215).positive : ℝ) -
        (markedGateSample 73 2336493315 2306416215).negative
      rw [pilotMarkedGateCap73Band84]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 84 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 85 at withinRight
      rw [pilotMarkedEdgeExact73_84] at withinLeft
      rw [pilotMarkedEdgeExact73_85] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band84 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2306416215 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2336493315 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 85⌋₊ = 84616
      rw [pilotMarkedEdgeExact73_85]
      exact pilotMarkedPhysicalFloorCap73Edge85
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 86⌋₊ = 91872
      rw [pilotMarkedEdgeExact73_86]
      exact pilotMarkedPhysicalFloorCap73Edge86
    · change 0 ≤ ((markedGateSample 73 2318881021 2288639423).positive : ℝ) -
        (markedGateSample 73 2318881021 2288639423).negative
      rw [pilotMarkedGateCap73Band85]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 85 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 86 at withinRight
      rw [pilotMarkedEdgeExact73_85] at withinLeft
      rw [pilotMarkedEdgeExact73_86] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band85 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2288639423 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2318881021 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 86⌋₊ = 91872
      rw [pilotMarkedEdgeExact73_86]
      exact pilotMarkedPhysicalFloorCap73Edge86
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 87⌋₊ = 99750
      rw [pilotMarkedEdgeExact73_87]
      exact pilotMarkedPhysicalFloorCap73Edge87
    · change 0 ≤ ((markedGateSample 73 2301282952 2270945101).positive : ℝ) -
        (markedGateSample 73 2301282952 2270945101).negative
      rw [pilotMarkedGateCap73Band86]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 86 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 87 at withinRight
      rw [pilotMarkedEdgeExact73_86] at withinLeft
      rw [pilotMarkedEdgeExact73_87] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band86 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2270945101 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2301282952 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 87⌋₊ = 99750
      rw [pilotMarkedEdgeExact73_87]
      exact pilotMarkedPhysicalFloorCap73Edge87
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 88⌋₊ = 108304
      rw [pilotMarkedEdgeExact73_88]
      exact pilotMarkedPhysicalFloorCap73Edge88
    · change 0 ≤ ((markedGateSample 73 2283633469 2253194127).positive : ℝ) -
        (markedGateSample 73 2283633469 2253194127).negative
      rw [pilotMarkedGateCap73Band87]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 87 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 88 at withinRight
      rw [pilotMarkedEdgeExact73_87] at withinLeft
      rw [pilotMarkedEdgeExact73_88] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band87 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2253194127 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2283633469 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 88⌋₊ = 108304
      rw [pilotMarkedEdgeExact73_88]
      exact pilotMarkedPhysicalFloorCap73Edge88
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 89⌋₊ = 117591
      rw [pilotMarkedEdgeExact73_89]
      exact pilotMarkedPhysicalFloorCap73Edge89
    · change 0 ≤ ((markedGateSample 73 2265950847 2235494568).positive : ℝ) -
        (markedGateSample 73 2265950847 2235494568).negative
      rw [pilotMarkedGateCap73Band88]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 88 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 89 at withinRight
      rw [pilotMarkedEdgeExact73_88] at withinLeft
      rw [pilotMarkedEdgeExact73_89] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band88 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2235494568 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2265950847 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 89⌋₊ = 117591
      rw [pilotMarkedEdgeExact73_89]
      exact pilotMarkedPhysicalFloorCap73Edge89
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 90⌋₊ = 127675
      rw [pilotMarkedEdgeExact73_90]
      exact pilotMarkedPhysicalFloorCap73Edge90
    · change 0 ≤ ((markedGateSample 73 2248352505 2217758721).positive : ℝ) -
        (markedGateSample 73 2248352505 2217758721).negative
      rw [pilotMarkedGateCap73Band89]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 89 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 90 at withinRight
      rw [pilotMarkedEdgeExact73_89] at withinLeft
      rw [pilotMarkedEdgeExact73_90] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band89 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2217758721 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2248352505 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 90⌋₊ = 127675
      rw [pilotMarkedEdgeExact73_90]
      exact pilotMarkedPhysicalFloorCap73Edge90
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 91⌋₊ = 138623
      rw [pilotMarkedEdgeExact73_91]
      exact pilotMarkedPhysicalFloorCap73Edge91
    · change 0 ≤ ((markedGateSample 73 2230763964 2200038765).positive : ℝ) -
        (markedGateSample 73 2230763964 2200038765).negative
      rw [pilotMarkedGateCap73Band90]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 90 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 91 at withinRight
      rw [pilotMarkedEdgeExact73_90] at withinLeft
      rw [pilotMarkedEdgeExact73_91] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band90 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2200038765 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2230763964 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 91⌋₊ = 138623
      rw [pilotMarkedEdgeExact73_91]
      exact pilotMarkedPhysicalFloorCap73Edge91
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 92⌋₊ = 150510
      rw [pilotMarkedEdgeExact73_92]
      exact pilotMarkedPhysicalFloorCap73Edge92
    · change 0 ≤ ((markedGateSample 73 2213133367 2182319987).positive : ℝ) -
        (markedGateSample 73 2213133367 2182319987).negative
      rw [pilotMarkedGateCap73Band91]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 91 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 92 at withinRight
      rw [pilotMarkedEdgeExact73_91] at withinLeft
      rw [pilotMarkedEdgeExact73_92] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band91 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2182319987 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2213133367 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 92⌋₊ = 150510
      rw [pilotMarkedEdgeExact73_92]
      exact pilotMarkedPhysicalFloorCap73Edge92
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 93⌋₊ = 163417
      rw [pilotMarkedEdgeExact73_93]
      exact pilotMarkedPhysicalFloorCap73Edge93
    · change 0 ≤ ((markedGateSample 73 2195504326 2164589598).positive : ℝ) -
        (markedGateSample 73 2195504326 2164589598).negative
      rw [pilotMarkedGateCap73Band92]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 92 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 93 at withinRight
      rw [pilotMarkedEdgeExact73_92] at withinLeft
      rw [pilotMarkedEdgeExact73_93] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band92 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2164589598 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2195504326 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 93⌋₊ = 163417
      rw [pilotMarkedEdgeExact73_93]
      exact pilotMarkedPhysicalFloorCap73Edge93
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 94⌋₊ = 177430
      rw [pilotMarkedEdgeExact73_94]
      exact pilotMarkedPhysicalFloorCap73Edge94
    · change 0 ≤ ((markedGateSample 73 2177864067 2146873888).positive : ℝ) -
        (markedGateSample 73 2177864067 2146873888).negative
      rw [pilotMarkedGateCap73Band93]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 93 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 94 at withinRight
      rw [pilotMarkedEdgeExact73_93] at withinLeft
      rw [pilotMarkedEdgeExact73_94] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band93 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2146873888 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2177864067 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 94⌋₊ = 177430
      rw [pilotMarkedEdgeExact73_94]
      exact pilotMarkedPhysicalFloorCap73Edge94
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 95⌋₊ = 192644
      rw [pilotMarkedEdgeExact73_95]
      exact pilotMarkedPhysicalFloorCap73Edge95
    · change 0 ≤ ((markedGateSample 73 2160255608 2129159408).positive : ℝ) -
        (markedGateSample 73 2160255608 2129159408).negative
      rw [pilotMarkedGateCap73Band94]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 94 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 95 at withinRight
      rw [pilotMarkedEdgeExact73_94] at withinLeft
      rw [pilotMarkedEdgeExact73_95] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band94 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2129159408 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2160255608 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical
  · refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 95⌋₊ = 192644
      rw [pilotMarkedEdgeExact73_95]
      exact pilotMarkedPhysicalFloorCap73Edge95
    · change ⌊markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 96⌋₊ = 209164
      rw [pilotMarkedEdgeExact73_96]
      exact pilotMarkedPhysicalFloorCap73Edge96
    · change 0 ≤ ((markedGateSample 73 2142603688 2111436569).positive : ℝ) -
        (markedGateSample 73 2142603688 2111436569).negative
      rw [pilotMarkedGateCap73Band95]
      norm_num
    · intro mark above prime withinLeft withinRight
      change markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 95 < (mark : ℝ) at withinLeft
      change (mark : ℝ) ≤ markedBandPhysicalEdge (4643 / 100 : ℝ) (4667 / 100 : ℝ) 96 96 at withinRight
      rw [pilotMarkedEdgeExact73_95] at withinLeft
      rw [pilotMarkedEdgeExact73_96] at withinRight
      have physical := pilotMarkedPhysicalBandCap73Band95 lengthLeft lengthRight
        above prime withinLeft withinRight
      change (2111436569 : ℝ) / markedLabelScale ≤ ordinaryMarkedLevel length mark / length ∧
        ordinaryMarkedLevel length mark / length ≤ (2142603688 : ℝ) / markedLabelScale
      norm_num [markedLabelScale] at physical ⊢
      exact physical

set_option maxRecDepth 20000 in
theorem pilotMarkedBandSumEq73 :
    (∑ index : Fin 96, (markedBandPrimaryNumerator 73 (pilotMarkedBandAt73 index) : ℝ) /
      markedPrimaryDenominator 73) = markedPrimaryPrice 73 pilotMarkedBands73 := by
  have indices : (List.finRange 96).toFinset = Finset.univ := by ext; simp
  have distinct : (List.finRange 96).Nodup := by decide +kernel
  have entries : (List.finRange 96).map pilotMarkedBandAt73 = pilotMarkedBands73 := rfl
  rw [← indices, List.sum_toFinset _ distinct, ← markedBandPrice_list_sum, ← entries, List.map_map]
  rfl

#print axioms pilotMarkedBandCertificate73
#print axioms pilotMarkedBandSumEq73

end UnifiedSievePilot
