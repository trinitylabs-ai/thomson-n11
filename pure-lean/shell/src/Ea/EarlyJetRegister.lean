import EarlyJetPackedChecks
namespace Thomson.EarlyJet.Packed
open Packet
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

theorem register_sites : ∀ i, checkSite i (sites i) := by decide +kernel

def checkPair (e : PairRow) : Bool :=
  decide (validPair e ∧ -2*scale ≤ e.c ∧ e.c ≤ 2*scale)

theorem pair0 : (data.take 5).all checkPair = true := by decide +kernel
theorem charge0 : g4 0 ≤ 103*m := by decide +kernel
end Thomson.EarlyJet.Packed
