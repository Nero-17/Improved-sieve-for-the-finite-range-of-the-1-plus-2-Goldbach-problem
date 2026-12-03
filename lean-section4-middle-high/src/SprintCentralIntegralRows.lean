import SprintCentralIntegralKernel

namespace UnifiedSievePilot.SprintCentralIntegral

/-- Dispatch each table row to its uniquely assigned data shard. -/
def rowsByHeight (select : Nat → NaturalBounds) : NaturalBounds :=
  ⟨fun height => (select height).untested height,
    fun height => (select height).tested height,
    fun height => (select height).extra height⟩

end UnifiedSievePilot.SprintCentralIntegral
