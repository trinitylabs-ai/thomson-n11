import PrismLayout5
import PrismNarrow
namespace Thomson.Prism.Route.B5.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_25_50 : List Nat := [prismNat% 64000000050025,prismNat% 64000000050026,prismNat% 64000000050027,prismNat% 64000000050028,prismNat% 64000000050029,prismNat% 64000000050030,prismNat% 64000000050031,prismNat% 64000000050032,prismNat% 64000000050033,prismNat% 64000000050034,prismNat% 64000000050035,prismNat% 64000000050036,prismNat% 64000000050037,prismNat% 64000000050038,prismNat% 64000000050039,prismNat% 64000000050040,prismNat% 64000000050041,prismNat% 64000000050042,prismNat% 64000000050043,prismNat% 64000000050044,prismNat% 64000000050045,prismNat% 64000000050046,prismNat% 64000000050047,prismNat% 64000000050048,prismNat% 64000000050049]
def mass_2_25_50 : Int := Stream.word (prismNat% 64001052025050)
theorem proved_2_25_50 : Run g2 (trace g2 (zeros base)) base cols_2_25_50 mass_2_25_50 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_25_50
end
end Thomson.Prism.Route.B5.Side64
