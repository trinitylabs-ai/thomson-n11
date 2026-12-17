import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_120_144 : List Nat := [prismNat% 42000000020120,prismNat% 42000000020121,prismNat% 42000000020122,prismNat% 42000000020123,prismNat% 42000000020124,prismNat% 42000000020125,prismNat% 42000000020126,prismNat% 42000000020127,prismNat% 42000000020128,prismNat% 42000000020129,prismNat% 42000000020130,prismNat% 42000000020131,prismNat% 42000000020132,prismNat% 42000000020133,prismNat% 42000000020134,prismNat% 42000000020135,prismNat% 42000000020136,prismNat% 42000000020137,prismNat% 42000000020138,prismNat% 42000000020139,prismNat% 42000000020140,prismNat% 42000000020141,prismNat% 42000000020142,prismNat% 42000000020143]
def mass_0_120_144 : Int := Stream.word (prismNat% 42001020120144)
theorem proved_0_120_144 : Run g0 (trace g0 (zeros base)) base cols_0_120_144 mass_0_120_144 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_120_144
end
end Thomson.Prism.Route.B2.Side42
