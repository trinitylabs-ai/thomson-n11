import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_23_46 : List Nat := [prismNat% 48000000030023,prismNat% 48000000030024,prismNat% 48000000030025,prismNat% 48000000030026,prismNat% 48000000030027,prismNat% 48000000030028,prismNat% 48000000030029,prismNat% 48000000030030,prismNat% 48000000030031,prismNat% 48000000030032,prismNat% 48000000030033,prismNat% 48000000030034,prismNat% 48000000030035,prismNat% 48000000030036,prismNat% 48000000030037,prismNat% 48000000030038,prismNat% 48000000030039,prismNat% 48000000030040,prismNat% 48000000030041,prismNat% 48000000030042,prismNat% 48000000030043,prismNat% 48000000030044,prismNat% 48000000030045]
def mass_0_23_46 : Int := Stream.word (prismNat% 48001030023046)
theorem proved_0_23_46 : Run g0 (trace g0 (zeros base)) base cols_0_23_46 mass_0_23_46 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_23_46
end
end Thomson.Prism.Route.B3.Side48
