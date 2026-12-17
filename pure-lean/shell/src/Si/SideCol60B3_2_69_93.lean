import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_69_93 : List Nat := [prismNat% 60000000030069,prismNat% 60000000030070,prismNat% 60000000030071,prismNat% 60000000030072,prismNat% 60000000030073,prismNat% 60000000030074,prismNat% 60000000030075,prismNat% 60000000030076,prismNat% 60000000030077,prismNat% 60000000030078,prismNat% 60000000030079,prismNat% 60000000030080,prismNat% 60000000030081,prismNat% 60000000030082,prismNat% 60000000030083,prismNat% 60000000030084,prismNat% 60000000030085,prismNat% 60000000030086,prismNat% 60000000030087,prismNat% 60000000030088,prismNat% 60000000030089,prismNat% 60000000030090,prismNat% 60000000030091,prismNat% 60000000030092]
def mass_2_69_93 : Int := Stream.word (prismNat% 60001032069093)
theorem proved_2_69_93 : Run g2 (trace g2 (zeros base)) base cols_2_69_93 mass_2_69_93 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_69_93
end
end Thomson.Prism.Route.B3.Side60
