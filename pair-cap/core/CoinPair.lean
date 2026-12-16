import CoinData
namespace Thomson.FixedRows.B6.Coin
open GridPoly Radix.Collection
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
theorem checkPair : Bank.zero (minus pairLeft pairRight) = true := by decide +kernel
end Thomson.FixedRows.B6.Coin
#print axioms Thomson.FixedRows.B6.Coin.checkPair
