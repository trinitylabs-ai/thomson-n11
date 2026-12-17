import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_24_48 : List Nat := [prismNat% 60000000010024,prismNat% 60000000010025,prismNat% 60000000010026,prismNat% 60000000010027,prismNat% 60000000010028,prismNat% 60000000010029,prismNat% 60000000010030,prismNat% 60000000010031,prismNat% 60000000010032,prismNat% 60000000010033,prismNat% 60000000010034,prismNat% 60000000010035,prismNat% 60000000010036,prismNat% 60000000010037,prismNat% 60000000010038,prismNat% 60000000010039,prismNat% 60000000010040,prismNat% 60000000010041,prismNat% 60000000010042,prismNat% 60000000010043,prismNat% 60000000010044,prismNat% 60000000010045,prismNat% 60000000010046,prismNat% 60000000010047]
def mass_0_24_48 : Int := Stream.word (prismNat% 60001010024048)
theorem proved_0_24_48 : Run g0 (trace g0 (zeros base)) base cols_0_24_48 mass_0_24_48 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_24_48
end
end Thomson.Prism.Route.B1.Side60
