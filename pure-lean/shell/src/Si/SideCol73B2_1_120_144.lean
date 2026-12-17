import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_120_144 : List Nat := [prismNat% 73000000020120,prismNat% 73000000020121,prismNat% 73000000020122,prismNat% 73000000020123,prismNat% 73000000020124,prismNat% 73000000020125,prismNat% 73000000020126,prismNat% 73000000020127,prismNat% 73000000020128,prismNat% 73000000020129,prismNat% 73000000020130,prismNat% 73000000020131,prismNat% 73000000020132,prismNat% 73000000020133,prismNat% 73000000020134,prismNat% 73000000020135,prismNat% 73000000020136,prismNat% 73000000020137,prismNat% 73000000020138,prismNat% 73000000020139,prismNat% 73000000020140,prismNat% 73000000020141,prismNat% 73000000020142,prismNat% 73000000020143]
def mass_1_120_144 : Int := Stream.word (prismNat% 73001021120144)
theorem proved_1_120_144 : Run g1 (trace g1 (zeros base)) base cols_1_120_144 mass_1_120_144 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_120_144
end
end Thomson.Prism.Route.B2.Side73
