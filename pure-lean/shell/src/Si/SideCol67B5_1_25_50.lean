import PrismLayout5
import PrismNarrow
namespace Thomson.Prism.Route.B5.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_25_50 : List Nat := [prismNat% 67000000050025,prismNat% 67000000050026,prismNat% 67000000050027,prismNat% 67000000050028,prismNat% 67000000050029,prismNat% 67000000050030,prismNat% 67000000050031,prismNat% 67000000050032,prismNat% 67000000050033,prismNat% 67000000050034,prismNat% 67000000050035,prismNat% 67000000050036,prismNat% 67000000050037,prismNat% 67000000050038,prismNat% 67000000050039,prismNat% 67000000050040,prismNat% 67000000050041,prismNat% 67000000050042,prismNat% 67000000050043,prismNat% 67000000050044,prismNat% 67000000050045,prismNat% 67000000050046,prismNat% 67000000050047,prismNat% 67000000050048,prismNat% 67000000050049]
def mass_1_25_50 : Int := Stream.word (prismNat% 67001051025050)
theorem proved_1_25_50 : Run g1 (trace g1 (zeros base)) base cols_1_25_50 mass_1_25_50 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_25_50
end
end Thomson.Prism.Route.B5.Side67
