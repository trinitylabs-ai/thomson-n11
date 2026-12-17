import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_24_49 : List Nat := [prismNat% 73000000000024,prismNat% 73000000000025,prismNat% 73000000000026,prismNat% 73000000000027,prismNat% 73000000000028,prismNat% 73000000000029,prismNat% 73000000000030,prismNat% 73000000000031,prismNat% 73000000000032,prismNat% 73000000000033,prismNat% 73000000000034,prismNat% 73000000000035,prismNat% 73000000000036,prismNat% 73000000000037,prismNat% 73000000000038,prismNat% 73000000000039,prismNat% 73000000000040,prismNat% 73000000000041,prismNat% 73000000000042,prismNat% 73000000000043,prismNat% 73000000000044,prismNat% 73000000000045,prismNat% 73000000000046,prismNat% 73000000000047,prismNat% 73000000000048]
def mass_0_24_49 : Int := Stream.word (prismNat% 73001000024049)
theorem proved_0_24_49 : Run g0 (trace g0 (zeros base)) base cols_0_24_49 mass_0_24_49 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_24_49
end
end Thomson.Prism.Route.B0.Side73
