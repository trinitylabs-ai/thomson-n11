import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_168_192 : List Nat := [prismNat% 67000000010168,prismNat% 67000000010169,prismNat% 67000000010170,prismNat% 67000000010171,prismNat% 67000000010172,prismNat% 67000000010173,prismNat% 67000000010174,prismNat% 67000000010175,prismNat% 67000000010176,prismNat% 67000000010177,prismNat% 67000000010178,prismNat% 67000000010179,prismNat% 67000000010180,prismNat% 67000000010181,prismNat% 67000000010182,prismNat% 67000000010183,prismNat% 67000000010184,prismNat% 67000000010185,prismNat% 67000000010186,prismNat% 67000000010187,prismNat% 67000000010188,prismNat% 67000000010189,prismNat% 67000000010190,prismNat% 67000000010191]
def mass_0_168_192 : Int := Stream.word (prismNat% 67001010168192)
theorem proved_0_168_192 : Run g0 (trace g0 (zeros base)) base cols_0_168_192 mass_0_168_192 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_168_192
end
end Thomson.Prism.Route.B1.Side67
