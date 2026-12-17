import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_24_48 : List Nat := [prismNat% 69000000020024,prismNat% 69000000020025,prismNat% 69000000020026,prismNat% 69000000020027,prismNat% 69000000020028,prismNat% 69000000020029,prismNat% 69000000020030,prismNat% 69000000020031,prismNat% 69000000020032,prismNat% 69000000020033,prismNat% 69000000020034,prismNat% 69000000020035,prismNat% 69000000020036,prismNat% 69000000020037,prismNat% 69000000020038,prismNat% 69000000020039,prismNat% 69000000020040,prismNat% 69000000020041,prismNat% 69000000020042,prismNat% 69000000020043,prismNat% 69000000020044,prismNat% 69000000020045,prismNat% 69000000020046,prismNat% 69000000020047]
def mass_1_24_48 : Int := Stream.word (prismNat% 69001021024048)
theorem proved_1_24_48 : Run g1 (trace g1 (zeros base)) base cols_1_24_48 mass_1_24_48 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_24_48
end
end Thomson.Prism.Route.B2.Side69
