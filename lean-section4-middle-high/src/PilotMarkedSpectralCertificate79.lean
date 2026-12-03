import PilotMarkedLowSpectrum
import PilotMarkedBandEndpoint
import PilotMarkedMainCertificate79
import PilotMarkedSpectrumActual79

namespace UnifiedSievePilot

open scoped BigOperators

def pilotMarkedSpectrumAt79 (index : Fin 96) : MarkedSpectrumBand :=
  pilotMarkedSpectrumBands79.get (Fin.cast (by rfl) index)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedSpectralCertificate79 :
    pilotMarkedBandSpectralCertificate 79 pilotMarkedBandAt79 pilotMarkedSpectrumAt79 := by
  intro index
  fin_cases index
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 77 84 at member
    change mark ≤ 83
    exact (markedBandPrimes_between (first := 83) (last := 83)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 84 91 at member
    change mark ≤ 89
    exact (markedBandPrimes_between (first := 89) (last := 89)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 91 99 at member
    change mark ≤ 97
    exact (markedBandPrimes_between (first := 97) (last := 97)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 99 107 at member
    change mark ≤ 107
    exact (markedBandPrimes_between (first := 101) (last := 107)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 107 117 at member
    change mark ≤ 113
    exact (markedBandPrimes_between (first := 109) (last := 113)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 117 127 at member
    change mark ≤ 127
    exact (markedBandPrimes_between (first := 127) (last := 127)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 127 138 at member
    change mark ≤ 137
    exact (markedBandPrimes_between (first := 131) (last := 137)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 138 150 at member
    change mark ≤ 149
    exact (markedBandPrimes_between (first := 139) (last := 149)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 150 162 at member
    change mark ≤ 157
    exact (markedBandPrimes_between (first := 151) (last := 157)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 162 176 at member
    change mark ≤ 173
    exact (markedBandPrimes_between (first := 163) (last := 173)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 176 192 at member
    change mark ≤ 191
    exact (markedBandPrimes_between (first := 179) (last := 191)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 192 208 at member
    change mark ≤ 199
    exact (markedBandPrimes_between (first := 193) (last := 199)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 208 226 at member
    change mark ≤ 223
    exact (markedBandPrimes_between (first := 211) (last := 223)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 226 245 at member
    change mark ≤ 241
    exact (markedBandPrimes_between (first := 227) (last := 241)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 245 266 at member
    change mark ≤ 263
    exact (markedBandPrimes_between (first := 251) (last := 263)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 266 289 at member
    change mark ≤ 283
    exact (markedBandPrimes_between (first := 269) (last := 283)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 289 314 at member
    change mark ≤ 313
    exact (markedBandPrimes_between (first := 293) (last := 313)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 314 341 at member
    change mark ≤ 337
    exact (markedBandPrimes_between (first := 317) (last := 337)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 341 370 at member
    change mark ≤ 367
    exact (markedBandPrimes_between (first := 347) (last := 367)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 370 402 at member
    change mark ≤ 401
    exact (markedBandPrimes_between (first := 373) (last := 401)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 402 437 at member
    change mark ≤ 433
    exact (markedBandPrimes_between (first := 409) (last := 433)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 437 474 at member
    change mark ≤ 467
    exact (markedBandPrimes_between (first := 439) (last := 467)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 474 515 at member
    change mark ≤ 509
    exact (markedBandPrimes_between (first := 479) (last := 509)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 515 559 at member
    change mark ≤ 557
    exact (markedBandPrimes_between (first := 521) (last := 557)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 559 607 at member
    change mark ≤ 607
    exact (markedBandPrimes_between (first := 563) (last := 607)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 607 659 at member
    change mark ≤ 659
    exact (markedBandPrimes_between (first := 613) (last := 659)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 659 716 at member
    change mark ≤ 709
    exact (markedBandPrimes_between (first := 661) (last := 709)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 716 777 at member
    change mark ≤ 773
    exact (markedBandPrimes_between (first := 719) (last := 773)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 777 844 at member
    change mark ≤ 839
    exact (markedBandPrimes_between (first := 787) (last := 839)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 844 916 at member
    change mark ≤ 911
    exact (markedBandPrimes_between (first := 853) (last := 911)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 916 995 at member
    change mark ≤ 991
    exact (markedBandPrimes_between (first := 919) (last := 991)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 995 1080 at member
    change mark ≤ 1069
    exact (markedBandPrimes_between (first := 997) (last := 1069)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 1080 1173 at member
    change mark ≤ 1171
    exact (markedBandPrimes_between (first := 1087) (last := 1171)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 1173 1274 at member
    change mark ≤ 1259
    exact (markedBandPrimes_between (first := 1181) (last := 1259)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 1274 1383 at member
    change mark ≤ 1381
    exact (markedBandPrimes_between (first := 1277) (last := 1381)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 1383 1502 at member
    change mark ≤ 1499
    exact (markedBandPrimes_between (first := 1399) (last := 1499)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 1502 1630 at member
    change mark ≤ 1627
    exact (markedBandPrimes_between (first := 1511) (last := 1627)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 1630 1770 at member
    change mark ≤ 1759
    exact (markedBandPrimes_between (first := 1637) (last := 1759)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 1770 1922 at member
    change mark ≤ 1913
    exact (markedBandPrimes_between (first := 1777) (last := 1913)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 1922 2087 at member
    change mark ≤ 2087
    exact (markedBandPrimes_between (first := 1931) (last := 2087)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 2087 2266 at member
    change mark ≤ 2251
    exact (markedBandPrimes_between (first := 2089) (last := 2251)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 2266 2460 at member
    change mark ≤ 2459
    exact (markedBandPrimes_between (first := 2267) (last := 2459)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 2460 2671 at member
    change mark ≤ 2671
    exact (markedBandPrimes_between (first := 2467) (last := 2671)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 2671 2900 at member
    change mark ≤ 2897
    exact (markedBandPrimes_between (first := 2677) (last := 2897)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 2900 3149 at member
    change mark ≤ 3137
    exact (markedBandPrimes_between (first := 2903) (last := 3137)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 3149 3419 at member
    change mark ≤ 3413
    exact (markedBandPrimes_between (first := 3163) (last := 3413)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 3419 3712 at member
    change mark ≤ 3709
    exact (markedBandPrimes_between (first := 3433) (last := 3709)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 3712 4031 at member
    change mark ≤ 4027
    exact (markedBandPrimes_between (first := 3719) (last := 4027)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 4031 4376 at member
    change mark ≤ 4373
    exact (markedBandPrimes_between (first := 4049) (last := 4373)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 4376 4752 at member
    change mark ≤ 4751
    exact (markedBandPrimes_between (first := 4391) (last := 4751)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 4752 5159 at member
    change mark ≤ 5153
    exact (markedBandPrimes_between (first := 4759) (last := 5153)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 5159 5602 at member
    change mark ≤ 5591
    exact (markedBandPrimes_between (first := 5167) (last := 5591)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 5602 6082 at member
    change mark ≤ 6079
    exact (markedBandPrimes_between (first := 5623) (last := 6079)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 6082 6604 at member
    change mark ≤ 6599
    exact (markedBandPrimes_between (first := 6089) (last := 6599)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 6604 7170 at member
    change mark ≤ 7159
    exact (markedBandPrimes_between (first := 6607) (last := 7159)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 7170 7785 at member
    change mark ≤ 7759
    exact (markedBandPrimes_between (first := 7177) (last := 7759)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 7785 8453 at member
    change mark ≤ 8447
    exact (markedBandPrimes_between (first := 7789) (last := 8447)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 8453 9177 at member
    change mark ≤ 9173
    exact (markedBandPrimes_between (first := 8461) (last := 9173)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 9177 9964 at member
    change mark ≤ 9949
    exact (markedBandPrimes_between (first := 9181) (last := 9949)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 9964 10819 at member
    change mark ≤ 10799
    exact (markedBandPrimes_between (first := 9967) (last := 10799)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 10819 11747 at member
    change mark ≤ 11743
    exact (markedBandPrimes_between (first := 10831) (last := 11743)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 11747 12754 at member
    change mark ≤ 12743
    exact (markedBandPrimes_between (first := 11777) (last := 12743)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 12754 13848 at member
    change mark ≤ 13841
    exact (markedBandPrimes_between (first := 12757) (last := 13841)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 13848 15035 at member
    change mark ≤ 15031
    exact (markedBandPrimes_between (first := 13859) (last := 15031)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 15035 16325 at member
    change mark ≤ 16319
    exact (markedBandPrimes_between (first := 15053) (last := 16319)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 16325 17724 at member
    change mark ≤ 17713
    exact (markedBandPrimes_between (first := 16333) (last := 17713)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 17724 19244 at member
    change mark ≤ 19237
    exact (markedBandPrimes_between (first := 17729) (last := 19237)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 19244 20895 at member
    change mark ≤ 20887
    exact (markedBandPrimes_between (first := 19249) (last := 20887)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 20895 22686 at member
    change mark ≤ 22679
    exact (markedBandPrimes_between (first := 20897) (last := 22679)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 22686 24632 at member
    change mark ≤ 24631
    exact (markedBandPrimes_between (first := 22691) (last := 24631)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 24632 26744 at member
    change mark ≤ 26737
    exact (markedBandPrimes_between (first := 24659) (last := 26737)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 26744 29037 at member
    change mark ≤ 29033
    exact (markedBandPrimes_between (first := 26759) (last := 29033)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 29037 31527 at member
    change mark ≤ 31517
    exact (markedBandPrimes_between (first := 29059) (last := 31517)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 31527 34231 at member
    change mark ≤ 34231
    exact (markedBandPrimes_between (first := 31531) (last := 34231)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 34231 37166 at member
    change mark ≤ 37159
    exact (markedBandPrimes_between (first := 34253) (last := 37159)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 37166 40353 at member
    change mark ≤ 40351
    exact (markedBandPrimes_between (first := 37171) (last := 40351)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 40353 43814 at member
    change mark ≤ 43801
    exact (markedBandPrimes_between (first := 40357) (last := 43801)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 43814 47571 at member
    change mark ≤ 47569
    exact (markedBandPrimes_between (first := 43853) (last := 47569)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 47571 51650 at member
    change mark ≤ 51647
    exact (markedBandPrimes_between (first := 47581) (last := 51647)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 51650 56079 at member
    change mark ≤ 56053
    exact (markedBandPrimes_between (first := 51659) (last := 56053)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 56079 60888 at member
    change mark ≤ 60887
    exact (markedBandPrimes_between (first := 56081) (last := 60887)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 60888 66109 at member
    change mark ≤ 66109
    exact (markedBandPrimes_between (first := 60889) (last := 66109)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 66109 71778 at member
    change mark ≤ 71777
    exact (markedBandPrimes_between (first := 66137) (last := 71777)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 71778 77933 at member
    change mark ≤ 77933
    exact (markedBandPrimes_between (first := 71789) (last := 77933)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 77933 84616 at member
    change mark ≤ 84589
    exact (markedBandPrimes_between (first := 77951) (last := 84589)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 84616 91872 at member
    change mark ≤ 91867
    exact (markedBandPrimes_between (first := 84629) (last := 91867)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 91872 99750 at member
    change mark ≤ 99733
    exact (markedBandPrimes_between (first := 91873) (last := 99733)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 99750 108304 at member
    change mark ≤ 108301
    exact (markedBandPrimes_between (first := 99761) (last := 108301)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 108304 117591 at member
    change mark ≤ 117577
    exact (markedBandPrimes_between (first := 108343) (last := 117577)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 117591 127675 at member
    change mark ≤ 127669
    exact (markedBandPrimes_between (first := 117617) (last := 127669)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 127675 138623 at member
    change mark ≤ 138617
    exact (markedBandPrimes_between (first := 127679) (last := 138617)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 138623 150510 at member
    change mark ≤ 150503
    exact (markedBandPrimes_between (first := 138629) (last := 150503)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 150510 163417 at member
    change mark ≤ 163417
    exact (markedBandPrimes_between (first := 150517) (last := 163417)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 163417 177430 at member
    change mark ≤ 177427
    exact (markedBandPrimes_between (first := 163433) (last := 177427)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 177430 192644 at member
    change mark ≤ 192637
    exact (markedBandPrimes_between (first := 177431) (last := 192637)
      (by decide +kernel) (by decide +kernel) member).2
  · refine ⟨by decide, rfl, rfl, rfl, by decide, ?_⟩
    intro mark member
    change mark ∈ markedBandPrimes 79 192644 209164 at member
    change mark ≤ 209159
    exact (markedBandPrimes_between (first := 192667) (last := 209159)
      (by decide +kernel) (by decide +kernel) member).2

set_option maxRecDepth 20000 in
theorem pilotMarkedSpectralWindowSum79 :
    (∑ index : Fin 96, markedSpectrumWindowValue (pilotMarkedSpectrumAt79 index)) =
      (pilotMarkedSpectrumBands79.map markedSpectrumWindowValue).sum := by
  have indices : (List.finRange 96).toFinset = Finset.univ := by ext; simp
  have distinct : (List.finRange 96).Nodup := by decide +kernel
  have entries : (List.finRange 96).map pilotMarkedSpectrumAt79 =
      pilotMarkedSpectrumBands79 := rfl
  rw [← indices, List.sum_toFinset _ distinct, ← entries, List.map_map]
  rfl

#print axioms pilotMarkedSpectralCertificate79
#print axioms pilotMarkedSpectralWindowSum79

end UnifiedSievePilot
