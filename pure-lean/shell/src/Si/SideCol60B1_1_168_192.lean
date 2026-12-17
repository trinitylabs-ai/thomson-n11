import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_168_192 : List Nat := [prismNat% 60000000010168,prismNat% 60000000010169,prismNat% 60000000010170,prismNat% 60000000010171,prismNat% 60000000010172,prismNat% 60000000010173,prismNat% 60000000010174,prismNat% 60000000010175,prismNat% 60000000010176,prismNat% 60000000010177,prismNat% 60000000010178,prismNat% 60000000010179,prismNat% 60000000010180,prismNat% 60000000010181,prismNat% 60000000010182,prismNat% 60000000010183,prismNat% 60000000010184,prismNat% 60000000010185,prismNat% 60000000010186,prismNat% 60000000010187,prismNat% 60000000010188,prismNat% 60000000010189,prismNat% 60000000010190,prismNat% 60000000010191]
def mass_1_168_192 : Int := Stream.word (prismNat% 60001011168192)
theorem proved_1_168_192 : Run g1 (trace g1 (zeros base)) base cols_1_168_192 mass_1_168_192 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_168_192
end
end Thomson.Prism.Route.B1.Side60
