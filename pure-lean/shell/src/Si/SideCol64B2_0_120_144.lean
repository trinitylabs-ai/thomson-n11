import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_120_144 : List Nat := [prismNat% 64000000020120,prismNat% 64000000020121,prismNat% 64000000020122,prismNat% 64000000020123,prismNat% 64000000020124,prismNat% 64000000020125,prismNat% 64000000020126,prismNat% 64000000020127,prismNat% 64000000020128,prismNat% 64000000020129,prismNat% 64000000020130,prismNat% 64000000020131,prismNat% 64000000020132,prismNat% 64000000020133,prismNat% 64000000020134,prismNat% 64000000020135,prismNat% 64000000020136,prismNat% 64000000020137,prismNat% 64000000020138,prismNat% 64000000020139,prismNat% 64000000020140,prismNat% 64000000020141,prismNat% 64000000020142,prismNat% 64000000020143]
def mass_0_120_144 : Int := Stream.word (prismNat% 64001020120144)
theorem proved_0_120_144 : Run g0 (trace g0 (zeros base)) base cols_0_120_144 mass_0_120_144 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_120_144
end
end Thomson.Prism.Route.B2.Side64
