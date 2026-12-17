import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_24_49 : List Nat := [prismNat% 67000000000024,prismNat% 67000000000025,prismNat% 67000000000026,prismNat% 67000000000027,prismNat% 67000000000028,prismNat% 67000000000029,prismNat% 67000000000030,prismNat% 67000000000031,prismNat% 67000000000032,prismNat% 67000000000033,prismNat% 67000000000034,prismNat% 67000000000035,prismNat% 67000000000036,prismNat% 67000000000037,prismNat% 67000000000038,prismNat% 67000000000039,prismNat% 67000000000040,prismNat% 67000000000041,prismNat% 67000000000042,prismNat% 67000000000043,prismNat% 67000000000044,prismNat% 67000000000045,prismNat% 67000000000046,prismNat% 67000000000047,prismNat% 67000000000048]
def mass_0_24_49 : Int := Stream.word (prismNat% 67001000024049)
theorem proved_0_24_49 : Run g0 (trace g0 (zeros base)) base cols_0_24_49 mass_0_24_49 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_24_49
end
end Thomson.Prism.Route.B0.Side67
