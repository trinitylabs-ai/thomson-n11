import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_24_49 : List Nat := [prismNat% 42000000000024,prismNat% 42000000000025,prismNat% 42000000000026,prismNat% 42000000000027,prismNat% 42000000000028,prismNat% 42000000000029,prismNat% 42000000000030,prismNat% 42000000000031,prismNat% 42000000000032,prismNat% 42000000000033,prismNat% 42000000000034,prismNat% 42000000000035,prismNat% 42000000000036,prismNat% 42000000000037,prismNat% 42000000000038,prismNat% 42000000000039,prismNat% 42000000000040,prismNat% 42000000000041,prismNat% 42000000000042,prismNat% 42000000000043,prismNat% 42000000000044,prismNat% 42000000000045,prismNat% 42000000000046,prismNat% 42000000000047,prismNat% 42000000000048]
def mass_0_24_49 : Int := Stream.word (prismNat% 42001000024049)
theorem proved_0_24_49 : Run g0 (trace g0 (zeros base)) base cols_0_24_49 mass_0_24_49 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_24_49
end
end Thomson.Prism.Route.B0.Side42
