import SprintCentralAbelFiniteMiddleCore

/-! Middle-prefix certificate isolated from the historical switched principal. -/

namespace ChenSections.SectionFour.UpperShortMiddleCertificate

open Real ShortReciprocalCertificate

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192

private theorem middleShortBlock_check0 :
    segmentBitmap (middleShortBlockStart 0 + 1) 12 = middleShortBitmap 0 ∧
      middleShortCumulative (0 + 1) = middleShortCumulative 0 + middleShortBlockSum 0 := by
  constructor <;> rfl

private theorem middleShortBlock_check1 :
    segmentBitmap (middleShortBlockStart 1 + 1) 12 = middleShortBitmap 1 ∧
      middleShortCumulative (1 + 1) = middleShortCumulative 1 + middleShortBlockSum 1 := by
  constructor <;> rfl

private theorem middleShortBlock_check2 :
    segmentBitmap (middleShortBlockStart 2 + 1) 12 = middleShortBitmap 2 ∧
      middleShortCumulative (2 + 1) = middleShortCumulative 2 + middleShortBlockSum 2 := by
  constructor <;> rfl

private theorem middleShortBlock_check3 :
    segmentBitmap (middleShortBlockStart 3 + 1) 12 = middleShortBitmap 3 ∧
      middleShortCumulative (3 + 1) = middleShortCumulative 3 + middleShortBlockSum 3 := by
  constructor <;> rfl

private theorem middleShortBlock_check4 :
    segmentBitmap (middleShortBlockStart 4 + 1) 12 = middleShortBitmap 4 ∧
      middleShortCumulative (4 + 1) = middleShortCumulative 4 + middleShortBlockSum 4 := by
  constructor <;> rfl

private theorem middleShortBlock_check5 :
    segmentBitmap (middleShortBlockStart 5 + 1) 12 = middleShortBitmap 5 ∧
      middleShortCumulative (5 + 1) = middleShortCumulative 5 + middleShortBlockSum 5 := by
  constructor <;> rfl

private theorem middleShortBlock_check6 :
    segmentBitmap (middleShortBlockStart 6 + 1) 12 = middleShortBitmap 6 ∧
      middleShortCumulative (6 + 1) = middleShortCumulative 6 + middleShortBlockSum 6 := by
  constructor <;> rfl

private theorem middleShortBlock_check7 :
    segmentBitmap (middleShortBlockStart 7 + 1) 12 = middleShortBitmap 7 ∧
      middleShortCumulative (7 + 1) = middleShortCumulative 7 + middleShortBlockSum 7 := by
  constructor <;> rfl

private theorem middleShortBlock_check8 :
    segmentBitmap (middleShortBlockStart 8 + 1) 12 = middleShortBitmap 8 ∧
      middleShortCumulative (8 + 1) = middleShortCumulative 8 + middleShortBlockSum 8 := by
  constructor <;> rfl

private theorem middleShortBlock_check9 :
    segmentBitmap (middleShortBlockStart 9 + 1) 12 = middleShortBitmap 9 ∧
      middleShortCumulative (9 + 1) = middleShortCumulative 9 + middleShortBlockSum 9 := by
  constructor <;> rfl

private theorem middleShortBlock_check10 :
    segmentBitmap (middleShortBlockStart 10 + 1) 12 = middleShortBitmap 10 ∧
      middleShortCumulative (10 + 1) = middleShortCumulative 10 + middleShortBlockSum 10 := by
  constructor <;> rfl

private theorem middleShortBlock_check11 :
    segmentBitmap (middleShortBlockStart 11 + 1) 12 = middleShortBitmap 11 ∧
      middleShortCumulative (11 + 1) = middleShortCumulative 11 + middleShortBlockSum 11 := by
  constructor <;> rfl

private theorem middleShortBlock_check12 :
    segmentBitmap (middleShortBlockStart 12 + 1) 12 = middleShortBitmap 12 ∧
      middleShortCumulative (12 + 1) = middleShortCumulative 12 + middleShortBlockSum 12 := by
  constructor <;> rfl

private theorem middleShortBlock_check13 :
    segmentBitmap (middleShortBlockStart 13 + 1) 12 = middleShortBitmap 13 ∧
      middleShortCumulative (13 + 1) = middleShortCumulative 13 + middleShortBlockSum 13 := by
  constructor <;> rfl

private theorem middleShortBlock_check14 :
    segmentBitmap (middleShortBlockStart 14 + 1) 12 = middleShortBitmap 14 ∧
      middleShortCumulative (14 + 1) = middleShortCumulative 14 + middleShortBlockSum 14 := by
  constructor <;> rfl

private theorem middleShortBlock_check15 :
    segmentBitmap (middleShortBlockStart 15 + 1) 12 = middleShortBitmap 15 ∧
      middleShortCumulative (15 + 1) = middleShortCumulative 15 + middleShortBlockSum 15 := by
  constructor <;> rfl

private theorem middleShortBlock_check16 :
    segmentBitmap (middleShortBlockStart 16 + 1) 12 = middleShortBitmap 16 ∧
      middleShortCumulative (16 + 1) = middleShortCumulative 16 + middleShortBlockSum 16 := by
  constructor <;> rfl

private theorem middleShortBlock_check17 :
    segmentBitmap (middleShortBlockStart 17 + 1) 12 = middleShortBitmap 17 ∧
      middleShortCumulative (17 + 1) = middleShortCumulative 17 + middleShortBlockSum 17 := by
  constructor <;> rfl

private theorem middleShortBlock_check18 :
    segmentBitmap (middleShortBlockStart 18 + 1) 12 = middleShortBitmap 18 ∧
      middleShortCumulative (18 + 1) = middleShortCumulative 18 + middleShortBlockSum 18 := by
  constructor <;> rfl

private theorem middleShortBlock_check19 :
    segmentBitmap (middleShortBlockStart 19 + 1) 12 = middleShortBitmap 19 ∧
      middleShortCumulative (19 + 1) = middleShortCumulative 19 + middleShortBlockSum 19 := by
  constructor <;> rfl

private theorem middleShortBlock_check20 :
    segmentBitmap (middleShortBlockStart 20 + 1) 12 = middleShortBitmap 20 ∧
      middleShortCumulative (20 + 1) = middleShortCumulative 20 + middleShortBlockSum 20 := by
  constructor <;> rfl

private theorem middleShortBlock_check21 :
    segmentBitmap (middleShortBlockStart 21 + 1) 12 = middleShortBitmap 21 ∧
      middleShortCumulative (21 + 1) = middleShortCumulative 21 + middleShortBlockSum 21 := by
  constructor <;> rfl

private theorem middleShortBlock_check22 :
    segmentBitmap (middleShortBlockStart 22 + 1) 12 = middleShortBitmap 22 ∧
      middleShortCumulative (22 + 1) = middleShortCumulative 22 + middleShortBlockSum 22 := by
  constructor <;> rfl

private theorem middleShortBlock_check23 :
    segmentBitmap (middleShortBlockStart 23 + 1) 12 = middleShortBitmap 23 ∧
      middleShortCumulative (23 + 1) = middleShortCumulative 23 + middleShortBlockSum 23 := by
  constructor <;> rfl

private theorem middleShortBlock_check24 :
    segmentBitmap (middleShortBlockStart 24 + 1) 12 = middleShortBitmap 24 ∧
      middleShortCumulative (24 + 1) = middleShortCumulative 24 + middleShortBlockSum 24 := by
  constructor <;> rfl

private theorem middleShortBlock_check25 :
    segmentBitmap (middleShortBlockStart 25 + 1) 12 = middleShortBitmap 25 ∧
      middleShortCumulative (25 + 1) = middleShortCumulative 25 + middleShortBlockSum 25 := by
  constructor <;> rfl

private theorem middleShortBlock_check26 :
    segmentBitmap (middleShortBlockStart 26 + 1) 12 = middleShortBitmap 26 ∧
      middleShortCumulative (26 + 1) = middleShortCumulative 26 + middleShortBlockSum 26 := by
  constructor <;> rfl

private theorem middleShortBlock_check27 :
    segmentBitmap (middleShortBlockStart 27 + 1) 12 = middleShortBitmap 27 ∧
      middleShortCumulative (27 + 1) = middleShortCumulative 27 + middleShortBlockSum 27 := by
  constructor <;> rfl

private theorem middleShortBlock_check28 :
    segmentBitmap (middleShortBlockStart 28 + 1) 12 = middleShortBitmap 28 ∧
      middleShortCumulative (28 + 1) = middleShortCumulative 28 + middleShortBlockSum 28 := by
  constructor <;> rfl

private theorem middleShortBlock_check29 :
    segmentBitmap (middleShortBlockStart 29 + 1) 12 = middleShortBitmap 29 ∧
      middleShortCumulative (29 + 1) = middleShortCumulative 29 + middleShortBlockSum 29 := by
  constructor <;> rfl

private theorem middleShortBlock_check30 :
    segmentBitmap (middleShortBlockStart 30 + 1) 12 = middleShortBitmap 30 ∧
      middleShortCumulative (30 + 1) = middleShortCumulative 30 + middleShortBlockSum 30 := by
  constructor <;> rfl

private theorem middleShortBlock_check31 :
    segmentBitmap (middleShortBlockStart 31 + 1) 12 = middleShortBitmap 31 ∧
      middleShortCumulative (31 + 1) = middleShortCumulative 31 + middleShortBlockSum 31 := by
  constructor <;> rfl

private theorem middleShortBlock_check32 :
    segmentBitmap (middleShortBlockStart 32 + 1) 12 = middleShortBitmap 32 ∧
      middleShortCumulative (32 + 1) = middleShortCumulative 32 + middleShortBlockSum 32 := by
  constructor <;> rfl

private theorem middleShortBlock_check33 :
    segmentBitmap (middleShortBlockStart 33 + 1) 12 = middleShortBitmap 33 ∧
      middleShortCumulative (33 + 1) = middleShortCumulative 33 + middleShortBlockSum 33 := by
  constructor <;> rfl

private theorem middleShortBlock_check34 :
    segmentBitmap (middleShortBlockStart 34 + 1) 12 = middleShortBitmap 34 ∧
      middleShortCumulative (34 + 1) = middleShortCumulative 34 + middleShortBlockSum 34 := by
  constructor <;> rfl

private theorem middleShortBlock_check35 :
    segmentBitmap (middleShortBlockStart 35 + 1) 12 = middleShortBitmap 35 ∧
      middleShortCumulative (35 + 1) = middleShortCumulative 35 + middleShortBlockSum 35 := by
  constructor <;> rfl

private theorem middleShortBlock_check36 :
    segmentBitmap (middleShortBlockStart 36 + 1) 12 = middleShortBitmap 36 ∧
      middleShortCumulative (36 + 1) = middleShortCumulative 36 + middleShortBlockSum 36 := by
  constructor <;> rfl

private theorem middleShortBlock_check37 :
    segmentBitmap (middleShortBlockStart 37 + 1) 12 = middleShortBitmap 37 ∧
      middleShortCumulative (37 + 1) = middleShortCumulative 37 + middleShortBlockSum 37 := by
  constructor <;> rfl

private theorem middleShortBlock_check38 :
    segmentBitmap (middleShortBlockStart 38 + 1) 12 = middleShortBitmap 38 ∧
      middleShortCumulative (38 + 1) = middleShortCumulative 38 + middleShortBlockSum 38 := by
  constructor <;> rfl

private theorem middleShortBlock_check39 :
    segmentBitmap (middleShortBlockStart 39 + 1) 12 = middleShortBitmap 39 ∧
      middleShortCumulative (39 + 1) = middleShortCumulative 39 + middleShortBlockSum 39 := by
  constructor <;> rfl

private theorem middleShortBlock_check40 :
    segmentBitmap (middleShortBlockStart 40 + 1) 12 = middleShortBitmap 40 ∧
      middleShortCumulative (40 + 1) = middleShortCumulative 40 + middleShortBlockSum 40 := by
  constructor <;> rfl

private theorem middleShortBlock_check41 :
    segmentBitmap (middleShortBlockStart 41 + 1) 12 = middleShortBitmap 41 ∧
      middleShortCumulative (41 + 1) = middleShortCumulative 41 + middleShortBlockSum 41 := by
  constructor <;> rfl

private theorem middleShortBlock_check42 :
    segmentBitmap (middleShortBlockStart 42 + 1) 12 = middleShortBitmap 42 ∧
      middleShortCumulative (42 + 1) = middleShortCumulative 42 + middleShortBlockSum 42 := by
  constructor <;> rfl

private theorem middleShortBlock_check43 :
    segmentBitmap (middleShortBlockStart 43 + 1) 12 = middleShortBitmap 43 ∧
      middleShortCumulative (43 + 1) = middleShortCumulative 43 + middleShortBlockSum 43 := by
  constructor <;> rfl

private theorem middleShortBlock_check44 :
    segmentBitmap (middleShortBlockStart 44 + 1) 12 = middleShortBitmap 44 ∧
      middleShortCumulative (44 + 1) = middleShortCumulative 44 + middleShortBlockSum 44 := by
  constructor <;> rfl

private theorem middleShortBlock_check45 :
    segmentBitmap (middleShortBlockStart 45 + 1) 12 = middleShortBitmap 45 ∧
      middleShortCumulative (45 + 1) = middleShortCumulative 45 + middleShortBlockSum 45 := by
  constructor <;> rfl

private theorem middleShortBlock_check46 :
    segmentBitmap (middleShortBlockStart 46 + 1) 12 = middleShortBitmap 46 ∧
      middleShortCumulative (46 + 1) = middleShortCumulative 46 + middleShortBlockSum 46 := by
  constructor <;> rfl

private theorem middleShortBlock_check47 :
    segmentBitmap (middleShortBlockStart 47 + 1) 12 = middleShortBitmap 47 ∧
      middleShortCumulative (47 + 1) = middleShortCumulative 47 + middleShortBlockSum 47 := by
  constructor <;> rfl

private theorem middleShortBlock_check48 :
    segmentBitmap (middleShortBlockStart 48 + 1) 12 = middleShortBitmap 48 ∧
      middleShortCumulative (48 + 1) = middleShortCumulative 48 + middleShortBlockSum 48 := by
  constructor <;> rfl

private theorem middleShortBlock_check49 :
    segmentBitmap (middleShortBlockStart 49 + 1) 12 = middleShortBitmap 49 ∧
      middleShortCumulative (49 + 1) = middleShortCumulative 49 + middleShortBlockSum 49 := by
  constructor <;> rfl

private theorem middleShortBlock_check50 :
    segmentBitmap (middleShortBlockStart 50 + 1) 12 = middleShortBitmap 50 ∧
      middleShortCumulative (50 + 1) = middleShortCumulative 50 + middleShortBlockSum 50 := by
  constructor <;> rfl

private theorem middleShortBlock_check51 :
    segmentBitmap (middleShortBlockStart 51 + 1) 12 = middleShortBitmap 51 ∧
      middleShortCumulative (51 + 1) = middleShortCumulative 51 + middleShortBlockSum 51 := by
  constructor <;> rfl

private theorem middleShortBlock_check52 :
    segmentBitmap (middleShortBlockStart 52 + 1) 12 = middleShortBitmap 52 ∧
      middleShortCumulative (52 + 1) = middleShortCumulative 52 + middleShortBlockSum 52 := by
  constructor <;> rfl

private theorem middleShortBlock_check53 :
    segmentBitmap (middleShortBlockStart 53 + 1) 12 = middleShortBitmap 53 ∧
      middleShortCumulative (53 + 1) = middleShortCumulative 53 + middleShortBlockSum 53 := by
  constructor <;> rfl

private theorem middleShortBlock_check54 :
    segmentBitmap (middleShortBlockStart 54 + 1) 12 = middleShortBitmap 54 ∧
      middleShortCumulative (54 + 1) = middleShortCumulative 54 + middleShortBlockSum 54 := by
  constructor <;> rfl

private theorem middleShortBlock_check55 :
    segmentBitmap (middleShortBlockStart 55 + 1) 12 = middleShortBitmap 55 ∧
      middleShortCumulative (55 + 1) = middleShortCumulative 55 + middleShortBlockSum 55 := by
  constructor <;> rfl

private theorem middleShortBlock_check56 :
    segmentBitmap (middleShortBlockStart 56 + 1) 12 = middleShortBitmap 56 ∧
      middleShortCumulative (56 + 1) = middleShortCumulative 56 + middleShortBlockSum 56 := by
  constructor <;> rfl

private theorem middleShortBlock_check57 :
    segmentBitmap (middleShortBlockStart 57 + 1) 12 = middleShortBitmap 57 ∧
      middleShortCumulative (57 + 1) = middleShortCumulative 57 + middleShortBlockSum 57 := by
  constructor <;> rfl

private theorem middleShortBlock_check58 :
    segmentBitmap (middleShortBlockStart 58 + 1) 12 = middleShortBitmap 58 ∧
      middleShortCumulative (58 + 1) = middleShortCumulative 58 + middleShortBlockSum 58 := by
  constructor <;> rfl

private theorem middleShortBlock_check59 :
    segmentBitmap (middleShortBlockStart 59 + 1) 12 = middleShortBitmap 59 ∧
      middleShortCumulative (59 + 1) = middleShortCumulative 59 + middleShortBlockSum 59 := by
  constructor <;> rfl

private theorem middleShortBlock_check60 :
    segmentBitmap (middleShortBlockStart 60 + 1) 12 = middleShortBitmap 60 ∧
      middleShortCumulative (60 + 1) = middleShortCumulative 60 + middleShortBlockSum 60 := by
  constructor <;> rfl

private theorem middleShortBlock_check61 :
    segmentBitmap (middleShortBlockStart 61 + 1) 12 = middleShortBitmap 61 ∧
      middleShortCumulative (61 + 1) = middleShortCumulative 61 + middleShortBlockSum 61 := by
  constructor <;> rfl

private theorem middleShortBlock_check62 :
    segmentBitmap (middleShortBlockStart 62 + 1) 12 = middleShortBitmap 62 ∧
      middleShortCumulative (62 + 1) = middleShortCumulative 62 + middleShortBlockSum 62 := by
  constructor <;> rfl

private theorem middleShortBlock_check63 :
    segmentBitmap (middleShortBlockStart 63 + 1) 12 = middleShortBitmap 63 ∧
      middleShortCumulative (63 + 1) = middleShortCumulative 63 + middleShortBlockSum 63 := by
  constructor <;> rfl

private theorem middleShortBlock_check64 :
    segmentBitmap (middleShortBlockStart 64 + 1) 12 = middleShortBitmap 64 ∧
      middleShortCumulative (64 + 1) = middleShortCumulative 64 + middleShortBlockSum 64 := by
  constructor <;> rfl

private theorem middleShortBlock_check65 :
    segmentBitmap (middleShortBlockStart 65 + 1) 12 = middleShortBitmap 65 ∧
      middleShortCumulative (65 + 1) = middleShortCumulative 65 + middleShortBlockSum 65 := by
  constructor <;> rfl

private theorem middleShortBlock_check66 :
    segmentBitmap (middleShortBlockStart 66 + 1) 12 = middleShortBitmap 66 ∧
      middleShortCumulative (66 + 1) = middleShortCumulative 66 + middleShortBlockSum 66 := by
  constructor <;> rfl

private theorem middleShortBlock_check67 :
    segmentBitmap (middleShortBlockStart 67 + 1) 12 = middleShortBitmap 67 ∧
      middleShortCumulative (67 + 1) = middleShortCumulative 67 + middleShortBlockSum 67 := by
  constructor <;> rfl

private theorem middleShortBlock_check68 :
    segmentBitmap (middleShortBlockStart 68 + 1) 12 = middleShortBitmap 68 ∧
      middleShortCumulative (68 + 1) = middleShortCumulative 68 + middleShortBlockSum 68 := by
  constructor <;> rfl

private theorem middleShortBlock_check69 :
    segmentBitmap (middleShortBlockStart 69 + 1) 12 = middleShortBitmap 69 ∧
      middleShortCumulative (69 + 1) = middleShortCumulative 69 + middleShortBlockSum 69 := by
  constructor <;> rfl

private theorem middleShortBlock_check70 :
    segmentBitmap (middleShortBlockStart 70 + 1) 12 = middleShortBitmap 70 ∧
      middleShortCumulative (70 + 1) = middleShortCumulative 70 + middleShortBlockSum 70 := by
  constructor <;> rfl

private theorem middleShortBlock_check71 :
    segmentBitmap (middleShortBlockStart 71 + 1) 12 = middleShortBitmap 71 ∧
      middleShortCumulative (71 + 1) = middleShortCumulative 71 + middleShortBlockSum 71 := by
  constructor <;> rfl

private theorem middleShortBlock_check72 :
    segmentBitmap (middleShortBlockStart 72 + 1) 12 = middleShortBitmap 72 ∧
      middleShortCumulative (72 + 1) = middleShortCumulative 72 + middleShortBlockSum 72 := by
  constructor <;> rfl

private theorem middleShortBlocks_checked (block : Fin 73) :
    segmentBitmap (middleShortBlockStart block.val + 1) 12 = middleShortBitmap block.val ∧
      middleShortCumulative (block.val + 1) = middleShortCumulative block.val + middleShortBlockSum block.val := by
  fin_cases block
  · exact middleShortBlock_check0
  · exact middleShortBlock_check1
  · exact middleShortBlock_check2
  · exact middleShortBlock_check3
  · exact middleShortBlock_check4
  · exact middleShortBlock_check5
  · exact middleShortBlock_check6
  · exact middleShortBlock_check7
  · exact middleShortBlock_check8
  · exact middleShortBlock_check9
  · exact middleShortBlock_check10
  · exact middleShortBlock_check11
  · exact middleShortBlock_check12
  · exact middleShortBlock_check13
  · exact middleShortBlock_check14
  · exact middleShortBlock_check15
  · exact middleShortBlock_check16
  · exact middleShortBlock_check17
  · exact middleShortBlock_check18
  · exact middleShortBlock_check19
  · exact middleShortBlock_check20
  · exact middleShortBlock_check21
  · exact middleShortBlock_check22
  · exact middleShortBlock_check23
  · exact middleShortBlock_check24
  · exact middleShortBlock_check25
  · exact middleShortBlock_check26
  · exact middleShortBlock_check27
  · exact middleShortBlock_check28
  · exact middleShortBlock_check29
  · exact middleShortBlock_check30
  · exact middleShortBlock_check31
  · exact middleShortBlock_check32
  · exact middleShortBlock_check33
  · exact middleShortBlock_check34
  · exact middleShortBlock_check35
  · exact middleShortBlock_check36
  · exact middleShortBlock_check37
  · exact middleShortBlock_check38
  · exact middleShortBlock_check39
  · exact middleShortBlock_check40
  · exact middleShortBlock_check41
  · exact middleShortBlock_check42
  · exact middleShortBlock_check43
  · exact middleShortBlock_check44
  · exact middleShortBlock_check45
  · exact middleShortBlock_check46
  · exact middleShortBlock_check47
  · exact middleShortBlock_check48
  · exact middleShortBlock_check49
  · exact middleShortBlock_check50
  · exact middleShortBlock_check51
  · exact middleShortBlock_check52
  · exact middleShortBlock_check53
  · exact middleShortBlock_check54
  · exact middleShortBlock_check55
  · exact middleShortBlock_check56
  · exact middleShortBlock_check57
  · exact middleShortBlock_check58
  · exact middleShortBlock_check59
  · exact middleShortBlock_check60
  · exact middleShortBlock_check61
  · exact middleShortBlock_check62
  · exact middleShortBlock_check63
  · exact middleShortBlock_check64
  · exact middleShortBlock_check65
  · exact middleShortBlock_check66
  · exact middleShortBlock_check67
  · exact middleShortBlock_check68
  · exact middleShortBlock_check69
  · exact middleShortBlock_check70
  · exact middleShortBlock_check71
  · exact middleShortBlock_check72

private theorem middleShortCells_check0 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 0 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check1 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 1 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check2 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 2 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check3 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 3 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check4 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 4 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check5 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 5 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check6 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 6 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check7 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 7 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check8 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 8 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check9 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 9 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check10 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 10 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check11 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 11 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check12 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 12 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check13 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 13 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check14 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 14 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check15 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 15 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check16 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 16 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check17 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 17 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check18 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 18 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check19 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 19 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check20 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 20 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check21 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 21 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check22 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 22 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check23 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 23 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check24 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 24 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check25 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 25 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check26 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 26 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check27 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 27 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check28 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 28 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check29 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 29 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check30 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 30 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check31 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 31 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check32 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 32 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check33 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 33 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check34 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 34 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check35 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 35 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check36 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 36 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check37 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 37 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check38 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 38 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check39 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 39 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check40 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 40 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check41 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 41 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check42 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 42 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check43 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 43 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check44 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 44 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check45 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 45 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check46 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 46 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check47 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 47 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check48 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 48 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check49 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 49 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check50 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 50 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check51 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 51 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check52 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 52 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check53 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 53 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check54 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 54 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check55 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 55 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check56 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 56 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check57 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 57 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check58 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 58 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check59 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 59 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check60 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 60 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check61 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 61 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check62 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 62 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check63 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 63 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check64 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 64 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check65 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 65 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check66 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 66 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check67 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 67 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check68 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 68 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check69 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 69 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check70 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 70 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check71 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 71 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check72 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 72 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check73 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 73 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check74 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 74 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check75 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 75 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check76 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 76 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check77 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 77 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check78 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 78 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check79 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 79 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check80 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 80 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check81 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 81 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check82 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 82 + index.val) = true := by
  decide +kernel

private theorem middleShortCells_check83 :
    ∀ index : Fin 8, middleShortCellCheck (8 * 83 + index.val) = true := by
  decide +kernel

private theorem middleShortCell_groups (group : Fin 84) :
    ∀ index : Fin 8, middleShortCellCheck (8 * group.val + index.val) = true := by
  fin_cases group
  · exact middleShortCells_check0
  · exact middleShortCells_check1
  · exact middleShortCells_check2
  · exact middleShortCells_check3
  · exact middleShortCells_check4
  · exact middleShortCells_check5
  · exact middleShortCells_check6
  · exact middleShortCells_check7
  · exact middleShortCells_check8
  · exact middleShortCells_check9
  · exact middleShortCells_check10
  · exact middleShortCells_check11
  · exact middleShortCells_check12
  · exact middleShortCells_check13
  · exact middleShortCells_check14
  · exact middleShortCells_check15
  · exact middleShortCells_check16
  · exact middleShortCells_check17
  · exact middleShortCells_check18
  · exact middleShortCells_check19
  · exact middleShortCells_check20
  · exact middleShortCells_check21
  · exact middleShortCells_check22
  · exact middleShortCells_check23
  · exact middleShortCells_check24
  · exact middleShortCells_check25
  · exact middleShortCells_check26
  · exact middleShortCells_check27
  · exact middleShortCells_check28
  · exact middleShortCells_check29
  · exact middleShortCells_check30
  · exact middleShortCells_check31
  · exact middleShortCells_check32
  · exact middleShortCells_check33
  · exact middleShortCells_check34
  · exact middleShortCells_check35
  · exact middleShortCells_check36
  · exact middleShortCells_check37
  · exact middleShortCells_check38
  · exact middleShortCells_check39
  · exact middleShortCells_check40
  · exact middleShortCells_check41
  · exact middleShortCells_check42
  · exact middleShortCells_check43
  · exact middleShortCells_check44
  · exact middleShortCells_check45
  · exact middleShortCells_check46
  · exact middleShortCells_check47
  · exact middleShortCells_check48
  · exact middleShortCells_check49
  · exact middleShortCells_check50
  · exact middleShortCells_check51
  · exact middleShortCells_check52
  · exact middleShortCells_check53
  · exact middleShortCells_check54
  · exact middleShortCells_check55
  · exact middleShortCells_check56
  · exact middleShortCells_check57
  · exact middleShortCells_check58
  · exact middleShortCells_check59
  · exact middleShortCells_check60
  · exact middleShortCells_check61
  · exact middleShortCells_check62
  · exact middleShortCells_check63
  · exact middleShortCells_check64
  · exact middleShortCells_check65
  · exact middleShortCells_check66
  · exact middleShortCells_check67
  · exact middleShortCells_check68
  · exact middleShortCells_check69
  · exact middleShortCells_check70
  · exact middleShortCells_check71
  · exact middleShortCells_check72
  · exact middleShortCells_check73
  · exact middleShortCells_check74
  · exact middleShortCells_check75
  · exact middleShortCells_check76
  · exact middleShortCells_check77
  · exact middleShortCells_check78
  · exact middleShortCells_check79
  · exact middleShortCells_check80
  · exact middleShortCells_check81
  · exact middleShortCells_check82
  · exact middleShortCells_check83

private theorem middleShortCells_checked (index : Fin 671) : middleShortCellCheck index.val = true := by
  have groupBound : index.val / 8 < 84 := by have := index.isLt; omega
  have checked := middleShortCell_groups ⟨index.val / 8, groupBound⟩
    ⟨index.val % 8, Nat.mod_lt _ (by decide)⟩
  change middleShortCellCheck (8 * (index.val / 8) + index.val % 8) = true at checked
  have reconstruction : 8 * (index.val / 8) + index.val % 8 = index.val :=
    (Nat.add_comm _ _).trans (Nat.mod_add_div index.val 8)
  rwa [reconstruction] at checked

/-- The strict reciprocal prefix bound across every possible middle short gate. -/
theorem middleShortPrefixBefore_defect_ge {x : ℝ} (lower : 24587 ≤ x) (upper : x ≤ 592900) :
    -(0.00025 : ℝ) ≤ shortReciprocalPrefixBefore x - log (log x) - 0.26157 :=
  middleShortPrefixBefore_defect_ge_of_checks (fun block => (middleShortBlocks_checked block).1)
    (fun block => (middleShortBlocks_checked block).2) middleShortCells_checked lower upper

#print axioms middleShortPrefixBefore_defect_ge

end ChenSections.SectionFour.UpperShortMiddleCertificate
