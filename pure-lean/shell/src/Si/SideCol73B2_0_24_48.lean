import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_24_48 : List Nat := [prismNat% 73000000020024,prismNat% 73000000020025,prismNat% 73000000020026,prismNat% 73000000020027,prismNat% 73000000020028,prismNat% 73000000020029,prismNat% 73000000020030,prismNat% 73000000020031,prismNat% 73000000020032,prismNat% 73000000020033,prismNat% 73000000020034,prismNat% 73000000020035,prismNat% 73000000020036,prismNat% 73000000020037,prismNat% 73000000020038,prismNat% 73000000020039,prismNat% 73000000020040,prismNat% 73000000020041,prismNat% 73000000020042,prismNat% 73000000020043,prismNat% 73000000020044,prismNat% 73000000020045,prismNat% 73000000020046,prismNat% 73000000020047]
def mass_0_24_48 : Int := Stream.word (prismNat% 73001020024048)
theorem proved_0_24_48 : Run g0 (trace g0 (zeros base)) base cols_0_24_48 mass_0_24_48 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_24_48
end
end Thomson.Prism.Route.B2.Side73
