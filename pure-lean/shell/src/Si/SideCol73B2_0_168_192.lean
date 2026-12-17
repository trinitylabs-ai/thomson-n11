import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_168_192 : List Nat := [prismNat% 73000000020168,prismNat% 73000000020169,prismNat% 73000000020170,prismNat% 73000000020171,prismNat% 73000000020172,prismNat% 73000000020173,prismNat% 73000000020174,prismNat% 73000000020175,prismNat% 73000000020176,prismNat% 73000000020177,prismNat% 73000000020178,prismNat% 73000000020179,prismNat% 73000000020180,prismNat% 73000000020181,prismNat% 73000000020182,prismNat% 73000000020183,prismNat% 73000000020184,prismNat% 73000000020185,prismNat% 73000000020186,prismNat% 73000000020187,prismNat% 73000000020188,prismNat% 73000000020189,prismNat% 73000000020190,prismNat% 73000000020191]
def mass_0_168_192 : Int := Stream.word (prismNat% 73001020168192)
theorem proved_0_168_192 : Run g0 (trace g0 (zeros base)) base cols_0_168_192 mass_0_168_192 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_168_192
end
end Thomson.Prism.Route.B2.Side73
