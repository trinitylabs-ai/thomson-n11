import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_24_48 : List Nat := [prismNat% 48000000010024,prismNat% 48000000010025,prismNat% 48000000010026,prismNat% 48000000010027,prismNat% 48000000010028,prismNat% 48000000010029,prismNat% 48000000010030,prismNat% 48000000010031,prismNat% 48000000010032,prismNat% 48000000010033,prismNat% 48000000010034,prismNat% 48000000010035,prismNat% 48000000010036,prismNat% 48000000010037,prismNat% 48000000010038,prismNat% 48000000010039,prismNat% 48000000010040,prismNat% 48000000010041,prismNat% 48000000010042,prismNat% 48000000010043,prismNat% 48000000010044,prismNat% 48000000010045,prismNat% 48000000010046,prismNat% 48000000010047]
def mass_2_24_48 : Int := Stream.word (prismNat% 48001012024048)
theorem proved_2_24_48 : Run g2 (trace g2 (zeros base)) base cols_2_24_48 mass_2_24_48 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_24_48
end
end Thomson.Prism.Route.B1.Side48
