import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_24_48 : List Nat := [prismNat% 69000000010024,prismNat% 69000000010025,prismNat% 69000000010026,prismNat% 69000000010027,prismNat% 69000000010028,prismNat% 69000000010029,prismNat% 69000000010030,prismNat% 69000000010031,prismNat% 69000000010032,prismNat% 69000000010033,prismNat% 69000000010034,prismNat% 69000000010035,prismNat% 69000000010036,prismNat% 69000000010037,prismNat% 69000000010038,prismNat% 69000000010039,prismNat% 69000000010040,prismNat% 69000000010041,prismNat% 69000000010042,prismNat% 69000000010043,prismNat% 69000000010044,prismNat% 69000000010045,prismNat% 69000000010046,prismNat% 69000000010047]
def mass_1_24_48 : Int := Stream.word (prismNat% 69001011024048)
theorem proved_1_24_48 : Run g1 (trace g1 (zeros base)) base cols_1_24_48 mass_1_24_48 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_24_48
end
end Thomson.Prism.Route.B1.Side69
