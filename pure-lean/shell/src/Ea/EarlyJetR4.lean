import EarlyJetR3
namespace Thomson.EarlyJet.Packed
open Packet
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
theorem pair5 : ((data.drop 45).take 10).all checkPair = true := by decide +kernel
theorem charge9 : g4 9 ≤ 103*m := by decide +kernel
theorem charge10 : g4 10 ≤ 103*m := by decide +kernel
end Thomson.EarlyJet.Packed
