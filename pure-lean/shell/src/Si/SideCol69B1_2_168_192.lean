import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_168_192 : List Nat := [prismNat% 69000000010168,prismNat% 69000000010169,prismNat% 69000000010170,prismNat% 69000000010171,prismNat% 69000000010172,prismNat% 69000000010173,prismNat% 69000000010174,prismNat% 69000000010175,prismNat% 69000000010176,prismNat% 69000000010177,prismNat% 69000000010178,prismNat% 69000000010179,prismNat% 69000000010180,prismNat% 69000000010181,prismNat% 69000000010182,prismNat% 69000000010183,prismNat% 69000000010184,prismNat% 69000000010185,prismNat% 69000000010186,prismNat% 69000000010187,prismNat% 69000000010188,prismNat% 69000000010189,prismNat% 69000000010190,prismNat% 69000000010191]
def mass_2_168_192 : Int := Stream.word (prismNat% 69001012168192)
theorem proved_2_168_192 : Run g2 (trace g2 (zeros base)) base cols_2_168_192 mass_2_168_192 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_168_192
end
end Thomson.Prism.Route.B1.Side69
