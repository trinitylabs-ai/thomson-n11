import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_168_192 : List Nat := [prismNat% 42000000010168,prismNat% 42000000010169,prismNat% 42000000010170,prismNat% 42000000010171,prismNat% 42000000010172,prismNat% 42000000010173,prismNat% 42000000010174,prismNat% 42000000010175,prismNat% 42000000010176,prismNat% 42000000010177,prismNat% 42000000010178,prismNat% 42000000010179,prismNat% 42000000010180,prismNat% 42000000010181,prismNat% 42000000010182,prismNat% 42000000010183,prismNat% 42000000010184,prismNat% 42000000010185,prismNat% 42000000010186,prismNat% 42000000010187,prismNat% 42000000010188,prismNat% 42000000010189,prismNat% 42000000010190,prismNat% 42000000010191]
def mass_0_168_192 : Int := Stream.word (prismNat% 42001010168192)
theorem proved_0_168_192 : Run g0 (trace g0 (zeros base)) base cols_0_168_192 mass_0_168_192 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_168_192
end
end Thomson.Prism.Route.B1.Side42
