import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_69_93 : List Nat := [prismNat% 67000000030069,prismNat% 67000000030070,prismNat% 67000000030071,prismNat% 67000000030072,prismNat% 67000000030073,prismNat% 67000000030074,prismNat% 67000000030075,prismNat% 67000000030076,prismNat% 67000000030077,prismNat% 67000000030078,prismNat% 67000000030079,prismNat% 67000000030080,prismNat% 67000000030081,prismNat% 67000000030082,prismNat% 67000000030083,prismNat% 67000000030084,prismNat% 67000000030085,prismNat% 67000000030086,prismNat% 67000000030087,prismNat% 67000000030088,prismNat% 67000000030089,prismNat% 67000000030090,prismNat% 67000000030091,prismNat% 67000000030092]
def mass_2_69_93 : Int := Stream.word (prismNat% 67001032069093)
theorem proved_2_69_93 : Run g2 (trace g2 (zeros base)) base cols_2_69_93 mass_2_69_93 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_69_93
end
end Thomson.Prism.Route.B3.Side67
