import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_69_93 : List Nat := [prismNat% 48000000030069,prismNat% 48000000030070,prismNat% 48000000030071,prismNat% 48000000030072,prismNat% 48000000030073,prismNat% 48000000030074,prismNat% 48000000030075,prismNat% 48000000030076,prismNat% 48000000030077,prismNat% 48000000030078,prismNat% 48000000030079,prismNat% 48000000030080,prismNat% 48000000030081,prismNat% 48000000030082,prismNat% 48000000030083,prismNat% 48000000030084,prismNat% 48000000030085,prismNat% 48000000030086,prismNat% 48000000030087,prismNat% 48000000030088,prismNat% 48000000030089,prismNat% 48000000030090,prismNat% 48000000030091,prismNat% 48000000030092]
def mass_1_69_93 : Int := Stream.word (prismNat% 48001031069093)
theorem proved_1_69_93 : Run g1 (trace g1 (zeros base)) base cols_1_69_93 mass_1_69_93 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_69_93
end
end Thomson.Prism.Route.B3.Side48
