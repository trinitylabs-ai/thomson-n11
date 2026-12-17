import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_120_144 : List Nat := [prismNat% 48000000020120,prismNat% 48000000020121,prismNat% 48000000020122,prismNat% 48000000020123,prismNat% 48000000020124,prismNat% 48000000020125,prismNat% 48000000020126,prismNat% 48000000020127,prismNat% 48000000020128,prismNat% 48000000020129,prismNat% 48000000020130,prismNat% 48000000020131,prismNat% 48000000020132,prismNat% 48000000020133,prismNat% 48000000020134,prismNat% 48000000020135,prismNat% 48000000020136,prismNat% 48000000020137,prismNat% 48000000020138,prismNat% 48000000020139,prismNat% 48000000020140,prismNat% 48000000020141,prismNat% 48000000020142,prismNat% 48000000020143]
def mass_1_120_144 : Int := Stream.word (prismNat% 48001021120144)
theorem proved_1_120_144 : Run g1 (trace g1 (zeros base)) base cols_1_120_144 mass_1_120_144 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_120_144
end
end Thomson.Prism.Route.B2.Side48
