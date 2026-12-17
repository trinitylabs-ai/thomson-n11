import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_120_144 : List Nat := [prismNat% 69000000020120,prismNat% 69000000020121,prismNat% 69000000020122,prismNat% 69000000020123,prismNat% 69000000020124,prismNat% 69000000020125,prismNat% 69000000020126,prismNat% 69000000020127,prismNat% 69000000020128,prismNat% 69000000020129,prismNat% 69000000020130,prismNat% 69000000020131,prismNat% 69000000020132,prismNat% 69000000020133,prismNat% 69000000020134,prismNat% 69000000020135,prismNat% 69000000020136,prismNat% 69000000020137,prismNat% 69000000020138,prismNat% 69000000020139,prismNat% 69000000020140,prismNat% 69000000020141,prismNat% 69000000020142,prismNat% 69000000020143]
def mass_2_120_144 : Int := Stream.word (prismNat% 69001022120144)
theorem proved_2_120_144 : Run g2 (trace g2 (zeros base)) base cols_2_120_144 mass_2_120_144 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_120_144
end
end Thomson.Prism.Route.B2.Side69
