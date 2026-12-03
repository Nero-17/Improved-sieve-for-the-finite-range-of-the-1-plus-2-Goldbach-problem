import SprintCentralOrdinaryEarlyFrozenCertificate
import SprintCentralOrdinaryEarlyFrozenPrimeList

namespace UnifiedSievePilot

noncomputable section

def centralEarlyFrozenFirstBand : List CentralEarlyFrozenCertificateRow :=
  [⟨11,4059075,3654642,13610015⟩, ⟨13,5226065,6560767,20452724⟩,
   ⟨17,5100369,7727858,16087687⟩, ⟨19,4672978,8229995,12757872⟩,
   ⟨23,3873496,7928263,9984746⟩]

def centralEarlyFrozenSecondBand : List CentralEarlyFrozenCertificateRow :=
  [⟨29,3174674,7435768,8120545⟩, ⟨31,2604494,6994810,6792479⟩,
   ⟨37,2105206,6446499,5709988⟩, ⟨41,1720289,5975875,4910056⟩,
   ⟨43,1404079,5476347,4236795⟩]

def centralEarlyFrozenThirdBand : List CentralEarlyFrozenCertificateRow :=
  [⟨47,1147199,4914135,3657607⟩, ⟨53,948755,4423309,3193822⟩,
   ⟨59,798785,3951973,2830315⟩, ⟨61,676382,3443187,2525230⟩, ⟨67,576379,3013203,2259344⟩]

def centralEarlyFrozenFourthBand : List CentralEarlyFrozenCertificateRow :=
  [⟨71,495728,2658997,2036775⟩, ⟨73,427222,2350831,1839322⟩, ⟨79,370032,2085844,1664972⟩,
   ⟨83,322764,1848662,1504587⟩, ⟨89,283317,1628196,1349843⟩]

def centralEarlyFrozenFifthBand : List CentralEarlyFrozenCertificateRow :=
  [⟨97,251067,1447172,1220631⟩, ⟨101,223922,1294258,1110197⟩, ⟨103,199911,1158441,1010526⟩,
   ⟨107,178686,1037880,920365⟩, ⟨109,159884,930682,838955⟩]

def centralEarlyFrozenSixthBand : List CentralEarlyFrozenCertificateRow :=
  [⟨113,143102,835403,765275⟩, ⟨127,129215,756221,702879⟩, ⟨131,117537,689495,650083⟩,
   ⟨137,107205,630252,602519⟩, ⟨139,97923,576870,559176⟩]

def centralEarlyFrozenSeventhBand : List CentralEarlyFrozenCertificateRow :=
  [⟨149,89753,529716,520237⟩, ⟨151,82496,487737,485321⟩, ⟨157,75932,449646,453161⟩,
   ⟨163,70077,415580,424072⟩, ⟨167,64788,384734,397451⟩]

def centralEarlyFrozenEighthBand : List CentralEarlyFrozenCertificateRow :=
  [⟨173,60004,356765,373012⟩, ⟨179,55698,331531,350724⟩, ⟨181,51718,308325,330031⟩,
   ⟨191,48127,287333,311046⟩, ⟨193,44865,268219,293646⟩]

def centralEarlyFrozenNinthBand : List CentralEarlyFrozenCertificateRow :=
  [⟨197,41839,250450,277273⟩, ⟨199,39030,233911,261875⟩, ⟨211,36495,218954,247757⟩,
   ⟨223,34264,205773,235229⟩, ⟨227,32234,193773,223762⟩]

def centralEarlyFrozenTenthBand : List CentralEarlyFrozenCertificateRow :=
  [⟨229,30330,182495,212884⟩, ⟨233,28546,171908,202560⟩, ⟨239,26894,162080,192881⟩,
   ⟨241,25345,152883,183748⟩, ⟨251,23916,144387,175213⟩]

def centralEarlyFrozenRows : List CentralEarlyFrozenCertificateRow :=
  centralEarlyFrozenFirstBand ++ centralEarlyFrozenSecondBand ++ centralEarlyFrozenThirdBand ++
  centralEarlyFrozenFourthBand ++ centralEarlyFrozenFifthBand ++ centralEarlyFrozenSixthBand ++
  centralEarlyFrozenSeventhBand ++ centralEarlyFrozenEighthBand ++ centralEarlyFrozenNinthBand ++
  centralEarlyFrozenTenthBand

theorem centralEarlyFrozenRows_primes :
    centralEarlyFrozenRows.map CentralEarlyFrozenCertificateRow.lastPrime = centralEarlyFrozenPrimes := by
  decide +kernel

private theorem centralEarlyFrozen_tick_sum_le (rows : List CentralEarlyFrozenCertificateRow)
    (price : ℕ → ℝ) (ticks : CentralEarlyFrozenCertificateRow → ℕ)
    (bounds : ∀ row ∈ rows, price row.lastPrime ≤ (ticks row : ℝ) / 10^10) :
    (rows.map fun row => price row.lastPrime).sum ≤ ((rows.map ticks).sum : ℝ) / 10^10 := by
  induction rows with
  | nil => norm_num
  | cons row rest recurse =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    exact add_le_add (bounds row (List.mem_cons_self ..))
      (recurse (fun other member => bounds other (List.mem_cons_of_mem _ member)))

theorem centralEarlyFrozenTotals_of_inequalities
    (rowReady : ∀ row ∈ centralEarlyFrozenRows,
      centralEarlyFrozenWeightedOld row.lastPrime ≤ (row.oldTicks : ℝ) / 10^10 ∧
      centralEarlyFrozenWeightedCross row.lastPrime ≤ (row.crossTicks : ℝ) / 10^10 ∧
      centralEarlyFrozenWeightedNew row.lastPrime ≤ (row.newTicks : ℝ) / 10^10) :
    (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedOld r) ≤ 0.004256 ∧
    (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedCross r) ≤ 0.011185 ∧
    (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedNew r) ≤ 0.014007 := by
  have support (price : ℕ → ℝ) :
      (centralEarlyFrozenRows.map fun row => price row.lastPrime).sum =
        ∑ r ∈ tailLastPrimeFinite, price r := by
    change (centralEarlyFrozenRows.map (price ∘ CentralEarlyFrozenCertificateRow.lastPrime)).sum = _
    rw [← List.map_map, centralEarlyFrozenRows_primes, centralEarlyFrozenPrimes_sum]
  constructor
  · rw [← support]
    exact (centralEarlyFrozen_tick_sum_le _ _ _ (fun row member => (rowReady row member).1)).trans
      (by norm_num [centralEarlyFrozenRows, centralEarlyFrozenFirstBand, centralEarlyFrozenSecondBand,
        centralEarlyFrozenThirdBand, centralEarlyFrozenFourthBand, centralEarlyFrozenFifthBand,
        centralEarlyFrozenSixthBand, centralEarlyFrozenSeventhBand, centralEarlyFrozenEighthBand,
        centralEarlyFrozenNinthBand, centralEarlyFrozenTenthBand])
  constructor
  · rw [← support]
    exact (centralEarlyFrozen_tick_sum_le _ _ _ (fun row member => (rowReady row member).2.1)).trans
      (by norm_num [centralEarlyFrozenRows, centralEarlyFrozenFirstBand, centralEarlyFrozenSecondBand,
        centralEarlyFrozenThirdBand, centralEarlyFrozenFourthBand, centralEarlyFrozenFifthBand,
        centralEarlyFrozenSixthBand, centralEarlyFrozenSeventhBand, centralEarlyFrozenEighthBand,
        centralEarlyFrozenNinthBand, centralEarlyFrozenTenthBand])
  · rw [← support]
    exact (centralEarlyFrozen_tick_sum_le _ _ _ (fun row member => (rowReady row member).2.2)).trans
      (by norm_num [centralEarlyFrozenRows, centralEarlyFrozenFirstBand, centralEarlyFrozenSecondBand,
        centralEarlyFrozenThirdBand, centralEarlyFrozenFourthBand, centralEarlyFrozenFifthBand,
        centralEarlyFrozenSixthBand, centralEarlyFrozenSeventhBand, centralEarlyFrozenEighthBand,
        centralEarlyFrozenNinthBand, centralEarlyFrozenTenthBand])

theorem centralEarlyFrozenTotals_of_checked (ready : centralEarlyFrozenRows.all centralEarlyFrozenRowCheck = true) :
    (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedOld r) ≤ 0.004256 ∧
    (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedCross r) ≤ 0.011185 ∧
    (∑ r ∈ tailLastPrimeFinite, centralEarlyFrozenWeightedNew r) ≤ 0.014007 :=
  centralEarlyFrozenTotals_of_inequalities
    (fun row member => centralEarlyFrozenRowCheck_sound (List.all_eq_true.mp ready row member))

end
end UnifiedSievePilot
