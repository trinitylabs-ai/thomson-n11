import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_168_192 : List Nat := [prismNat% 64000000010168,prismNat% 64000000010169,prismNat% 64000000010170,prismNat% 64000000010171,prismNat% 64000000010172,prismNat% 64000000010173,prismNat% 64000000010174,prismNat% 64000000010175,prismNat% 64000000010176,prismNat% 64000000010177,prismNat% 64000000010178,prismNat% 64000000010179,prismNat% 64000000010180,prismNat% 64000000010181,prismNat% 64000000010182,prismNat% 64000000010183,prismNat% 64000000010184,prismNat% 64000000010185,prismNat% 64000000010186,prismNat% 64000000010187,prismNat% 64000000010188,prismNat% 64000000010189,prismNat% 64000000010190,prismNat% 64000000010191]
def mass_0_168_192 : Int := Stream.word (prismNat% 64001010168192)
theorem proved_0_168_192 : Run g0 (trace g0 (zeros base)) base cols_0_168_192 mass_0_168_192 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_168_192
end
end Thomson.Prism.Route.B1.Side64
