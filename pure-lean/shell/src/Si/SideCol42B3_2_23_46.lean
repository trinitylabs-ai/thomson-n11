import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_23_46 : List Nat := [prismNat% 42000000030023,prismNat% 42000000030024,prismNat% 42000000030025,prismNat% 42000000030026,prismNat% 42000000030027,prismNat% 42000000030028,prismNat% 42000000030029,prismNat% 42000000030030,prismNat% 42000000030031,prismNat% 42000000030032,prismNat% 42000000030033,prismNat% 42000000030034,prismNat% 42000000030035,prismNat% 42000000030036,prismNat% 42000000030037,prismNat% 42000000030038,prismNat% 42000000030039,prismNat% 42000000030040,prismNat% 42000000030041,prismNat% 42000000030042,prismNat% 42000000030043,prismNat% 42000000030044,prismNat% 42000000030045]
def mass_2_23_46 : Int := Stream.word (prismNat% 42001032023046)
theorem proved_2_23_46 : Run g2 (trace g2 (zeros base)) base cols_2_23_46 mass_2_23_46 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_23_46
end
end Thomson.Prism.Route.B3.Side42
