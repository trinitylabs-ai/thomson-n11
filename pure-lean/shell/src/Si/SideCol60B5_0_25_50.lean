import PrismLayout5
import PrismNarrow
namespace Thomson.Prism.Route.B5.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_25_50 : List Nat := [prismNat% 60000000050025,prismNat% 60000000050026,prismNat% 60000000050027,prismNat% 60000000050028,prismNat% 60000000050029,prismNat% 60000000050030,prismNat% 60000000050031,prismNat% 60000000050032,prismNat% 60000000050033,prismNat% 60000000050034,prismNat% 60000000050035,prismNat% 60000000050036,prismNat% 60000000050037,prismNat% 60000000050038,prismNat% 60000000050039,prismNat% 60000000050040,prismNat% 60000000050041,prismNat% 60000000050042,prismNat% 60000000050043,prismNat% 60000000050044,prismNat% 60000000050045,prismNat% 60000000050046,prismNat% 60000000050047,prismNat% 60000000050048,prismNat% 60000000050049]
def mass_0_25_50 : Int := Stream.word (prismNat% 60001050025050)
theorem proved_0_25_50 : Run g0 (trace g0 (zeros base)) base cols_0_25_50 mass_0_25_50 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_25_50
end
end Thomson.Prism.Route.B5.Side60
