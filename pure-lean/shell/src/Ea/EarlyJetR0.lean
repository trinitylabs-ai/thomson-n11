import EarlyJetRegister
namespace Thomson.EarlyJet.Packed
open Packet
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
theorem pair1 : ((data.drop 5).take 10).all checkPair = true := by decide +kernel
theorem charge1 : g4 1 ≤ 103*m := by decide +kernel
theorem charge2 : g4 2 ≤ 103*m := by decide +kernel
end Thomson.EarlyJet.Packed
