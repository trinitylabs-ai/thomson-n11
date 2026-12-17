import EarlyJetR0
namespace Thomson.EarlyJet.Packed
open Packet
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
theorem pair2 : ((data.drop 15).take 10).all checkPair = true := by decide +kernel
theorem charge3 : g4 3 ≤ 103*m := by decide +kernel
theorem charge4 : g4 4 ≤ 103*m := by decide +kernel
end Thomson.EarlyJet.Packed
