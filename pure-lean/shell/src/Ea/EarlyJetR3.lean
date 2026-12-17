import EarlyJetR2
namespace Thomson.EarlyJet.Packed
open Packet
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
theorem pair4 : ((data.drop 35).take 10).all checkPair = true := by decide +kernel
theorem charge7 : g4 7 ≤ 103*m := by decide +kernel
theorem charge8 : g4 8 ≤ 103*m := by decide +kernel
end Thomson.EarlyJet.Packed
