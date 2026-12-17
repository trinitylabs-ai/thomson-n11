import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_69_93 : List Nat := [prismNat% 42000000030069,prismNat% 42000000030070,prismNat% 42000000030071,prismNat% 42000000030072,prismNat% 42000000030073,prismNat% 42000000030074,prismNat% 42000000030075,prismNat% 42000000030076,prismNat% 42000000030077,prismNat% 42000000030078,prismNat% 42000000030079,prismNat% 42000000030080,prismNat% 42000000030081,prismNat% 42000000030082,prismNat% 42000000030083,prismNat% 42000000030084,prismNat% 42000000030085,prismNat% 42000000030086,prismNat% 42000000030087,prismNat% 42000000030088,prismNat% 42000000030089,prismNat% 42000000030090,prismNat% 42000000030091,prismNat% 42000000030092]
def mass_1_69_93 : Int := Stream.word (prismNat% 42001031069093)
theorem proved_1_69_93 : Run g1 (trace g1 (zeros base)) base cols_1_69_93 mass_1_69_93 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_69_93
end
end Thomson.Prism.Route.B3.Side42
