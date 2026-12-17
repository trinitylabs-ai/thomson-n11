import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_296_320 : List Nat := [prismNat% 73000000000296,prismNat% 73000000000297,prismNat% 73000000000298,prismNat% 73000000000299,prismNat% 73000000000300,prismNat% 73000000000301,prismNat% 73000000000302,prismNat% 73000000000303,prismNat% 73000000000304,prismNat% 73000000000305,prismNat% 73000000000306,prismNat% 73000000000307,prismNat% 73000000000308,prismNat% 73000000000309,prismNat% 73000000000310,prismNat% 73000000000311,prismNat% 73000000000312,prismNat% 73000000000313,prismNat% 73000000000314,prismNat% 73000000000315,prismNat% 73000000000316,prismNat% 73000000000317,prismNat% 73000000000318,prismNat% 73000000000319]
def mass_2_296_320 : Int := Stream.word (prismNat% 73001002296320)
theorem proved_2_296_320 : Run g2 (trace g2 (zeros base)) base cols_2_296_320 mass_2_296_320 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_296_320
end
end Thomson.Prism.Route.B0.Side73
