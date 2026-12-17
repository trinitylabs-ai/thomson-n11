import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_23_46 : List Nat := [prismNat% 60000000030023,prismNat% 60000000030024,prismNat% 60000000030025,prismNat% 60000000030026,prismNat% 60000000030027,prismNat% 60000000030028,prismNat% 60000000030029,prismNat% 60000000030030,prismNat% 60000000030031,prismNat% 60000000030032,prismNat% 60000000030033,prismNat% 60000000030034,prismNat% 60000000030035,prismNat% 60000000030036,prismNat% 60000000030037,prismNat% 60000000030038,prismNat% 60000000030039,prismNat% 60000000030040,prismNat% 60000000030041,prismNat% 60000000030042,prismNat% 60000000030043,prismNat% 60000000030044,prismNat% 60000000030045]
def mass_1_23_46 : Int := Stream.word (prismNat% 60001031023046)
theorem proved_1_23_46 : Run g1 (trace g1 (zeros base)) base cols_1_23_46 mass_1_23_46 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_23_46
end
end Thomson.Prism.Route.B3.Side60
