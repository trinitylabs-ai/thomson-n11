import PrismLayout5
import PrismNarrow
namespace Thomson.Prism.Route.B5.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_25_50 : List Nat := [prismNat% 73000000050025,prismNat% 73000000050026,prismNat% 73000000050027,prismNat% 73000000050028,prismNat% 73000000050029,prismNat% 73000000050030,prismNat% 73000000050031,prismNat% 73000000050032,prismNat% 73000000050033,prismNat% 73000000050034,prismNat% 73000000050035,prismNat% 73000000050036,prismNat% 73000000050037,prismNat% 73000000050038,prismNat% 73000000050039,prismNat% 73000000050040,prismNat% 73000000050041,prismNat% 73000000050042,prismNat% 73000000050043,prismNat% 73000000050044,prismNat% 73000000050045,prismNat% 73000000050046,prismNat% 73000000050047,prismNat% 73000000050048,prismNat% 73000000050049]
def mass_1_25_50 : Int := Stream.word (prismNat% 73001051025050)
theorem proved_1_25_50 : Run g1 (trace g1 (zeros base)) base cols_1_25_50 mass_1_25_50 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_25_50
end
end Thomson.Prism.Route.B5.Side73
