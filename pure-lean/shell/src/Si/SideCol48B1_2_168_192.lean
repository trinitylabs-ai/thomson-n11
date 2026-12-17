import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_168_192 : List Nat := [prismNat% 48000000010168,prismNat% 48000000010169,prismNat% 48000000010170,prismNat% 48000000010171,prismNat% 48000000010172,prismNat% 48000000010173,prismNat% 48000000010174,prismNat% 48000000010175,prismNat% 48000000010176,prismNat% 48000000010177,prismNat% 48000000010178,prismNat% 48000000010179,prismNat% 48000000010180,prismNat% 48000000010181,prismNat% 48000000010182,prismNat% 48000000010183,prismNat% 48000000010184,prismNat% 48000000010185,prismNat% 48000000010186,prismNat% 48000000010187,prismNat% 48000000010188,prismNat% 48000000010189,prismNat% 48000000010190,prismNat% 48000000010191]
def mass_2_168_192 : Int := Stream.word (prismNat% 48001012168192)
theorem proved_2_168_192 : Run g2 (trace g2 (zeros base)) base cols_2_168_192 mass_2_168_192 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_168_192
end
end Thomson.Prism.Route.B1.Side48
