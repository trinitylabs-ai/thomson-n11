import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_69_93 : List Nat := [prismNat% 64000000030069,prismNat% 64000000030070,prismNat% 64000000030071,prismNat% 64000000030072,prismNat% 64000000030073,prismNat% 64000000030074,prismNat% 64000000030075,prismNat% 64000000030076,prismNat% 64000000030077,prismNat% 64000000030078,prismNat% 64000000030079,prismNat% 64000000030080,prismNat% 64000000030081,prismNat% 64000000030082,prismNat% 64000000030083,prismNat% 64000000030084,prismNat% 64000000030085,prismNat% 64000000030086,prismNat% 64000000030087,prismNat% 64000000030088,prismNat% 64000000030089,prismNat% 64000000030090,prismNat% 64000000030091,prismNat% 64000000030092]
def mass_0_69_93 : Int := Stream.word (prismNat% 64001030069093)
theorem proved_0_69_93 : Run g0 (trace g0 (zeros base)) base cols_0_69_93 mass_0_69_93 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_69_93
end
end Thomson.Prism.Route.B3.Side64
