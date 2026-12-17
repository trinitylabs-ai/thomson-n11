import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_23_46 : List Nat := [prismNat% 64000000030023,prismNat% 64000000030024,prismNat% 64000000030025,prismNat% 64000000030026,prismNat% 64000000030027,prismNat% 64000000030028,prismNat% 64000000030029,prismNat% 64000000030030,prismNat% 64000000030031,prismNat% 64000000030032,prismNat% 64000000030033,prismNat% 64000000030034,prismNat% 64000000030035,prismNat% 64000000030036,prismNat% 64000000030037,prismNat% 64000000030038,prismNat% 64000000030039,prismNat% 64000000030040,prismNat% 64000000030041,prismNat% 64000000030042,prismNat% 64000000030043,prismNat% 64000000030044,prismNat% 64000000030045]
def mass_2_23_46 : Int := Stream.word (prismNat% 64001032023046)
theorem proved_2_23_46 : Run g2 (trace g2 (zeros base)) base cols_2_23_46 mass_2_23_46 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_23_46
end
end Thomson.Prism.Route.B3.Side64
