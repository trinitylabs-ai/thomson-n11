import CoinData
namespace Thomson.FixedRows.B6.Coin
open GridPoly Radix.Collection
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
def order : Radix.Vec → Radix.Vec
  | [] => []
  | a::as => join 1024 [a] (order as)
def termsMixed : List Arm :=
  (vd,Radix.scale (-1) (order (tripleRows v))) ::
  (wd,Radix.scale (-1) (singles ww)) :: mapped
theorem checkMixed : test tt termsMixed := by decide +kernel
end Thomson.FixedRows.B6.Coin
#print axioms Thomson.FixedRows.B6.Coin.checkMixed
