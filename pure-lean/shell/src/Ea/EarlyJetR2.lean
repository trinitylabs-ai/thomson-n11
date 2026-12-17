import EarlyJetR1
namespace Thomson.EarlyJet.Packed
open Packet
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
theorem pair3 : ((data.drop 25).take 10).all checkPair = true := by decide +kernel
theorem charge5 : g4 5 ≤ 103*m := by decide +kernel
theorem charge6 : g4 6 ≤ 103*m := by decide +kernel
end Thomson.EarlyJet.Packed
