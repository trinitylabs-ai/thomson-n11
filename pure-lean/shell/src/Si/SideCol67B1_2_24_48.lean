import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_24_48 : List Nat := [prismNat% 67000000010024,prismNat% 67000000010025,prismNat% 67000000010026,prismNat% 67000000010027,prismNat% 67000000010028,prismNat% 67000000010029,prismNat% 67000000010030,prismNat% 67000000010031,prismNat% 67000000010032,prismNat% 67000000010033,prismNat% 67000000010034,prismNat% 67000000010035,prismNat% 67000000010036,prismNat% 67000000010037,prismNat% 67000000010038,prismNat% 67000000010039,prismNat% 67000000010040,prismNat% 67000000010041,prismNat% 67000000010042,prismNat% 67000000010043,prismNat% 67000000010044,prismNat% 67000000010045,prismNat% 67000000010046,prismNat% 67000000010047]
def mass_2_24_48 : Int := Stream.word (prismNat% 67001012024048)
theorem proved_2_24_48 : Run g2 (trace g2 (zeros base)) base cols_2_24_48 mass_2_24_48 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_24_48
end
end Thomson.Prism.Route.B1.Side67
