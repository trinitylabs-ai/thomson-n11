import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_24_48 : List Nat := [prismNat% 67000000020024,prismNat% 67000000020025,prismNat% 67000000020026,prismNat% 67000000020027,prismNat% 67000000020028,prismNat% 67000000020029,prismNat% 67000000020030,prismNat% 67000000020031,prismNat% 67000000020032,prismNat% 67000000020033,prismNat% 67000000020034,prismNat% 67000000020035,prismNat% 67000000020036,prismNat% 67000000020037,prismNat% 67000000020038,prismNat% 67000000020039,prismNat% 67000000020040,prismNat% 67000000020041,prismNat% 67000000020042,prismNat% 67000000020043,prismNat% 67000000020044,prismNat% 67000000020045,prismNat% 67000000020046,prismNat% 67000000020047]
def mass_2_24_48 : Int := Stream.word (prismNat% 67001022024048)
theorem proved_2_24_48 : Run g2 (trace g2 (zeros base)) base cols_2_24_48 mass_2_24_48 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_24_48
end
end Thomson.Prism.Route.B2.Side67
