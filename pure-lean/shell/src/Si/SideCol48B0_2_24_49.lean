import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_24_49 : List Nat := [prismNat% 48000000000024,prismNat% 48000000000025,prismNat% 48000000000026,prismNat% 48000000000027,prismNat% 48000000000028,prismNat% 48000000000029,prismNat% 48000000000030,prismNat% 48000000000031,prismNat% 48000000000032,prismNat% 48000000000033,prismNat% 48000000000034,prismNat% 48000000000035,prismNat% 48000000000036,prismNat% 48000000000037,prismNat% 48000000000038,prismNat% 48000000000039,prismNat% 48000000000040,prismNat% 48000000000041,prismNat% 48000000000042,prismNat% 48000000000043,prismNat% 48000000000044,prismNat% 48000000000045,prismNat% 48000000000046,prismNat% 48000000000047,prismNat% 48000000000048]
def mass_2_24_49 : Int := Stream.word (prismNat% 48001002024049)
theorem proved_2_24_49 : Run g2 (trace g2 (zeros base)) base cols_2_24_49 mass_2_24_49 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_24_49
end
end Thomson.Prism.Route.B0.Side48
