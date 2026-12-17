import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_187_210 : List Nat := [prismNat% 48000000030187,prismNat% 48000000030188,prismNat% 48000000030189,prismNat% 48000000030190,prismNat% 48000000030191,prismNat% 48000000030192,prismNat% 48000000030193,prismNat% 48000000030194,prismNat% 48000000030195,prismNat% 48000000030196,prismNat% 48000000030197,prismNat% 48000000030198,prismNat% 48000000030199,prismNat% 48000000030200,prismNat% 48000000030201,prismNat% 48000000030202,prismNat% 48000000030203,prismNat% 48000000030204,prismNat% 48000000030205,prismNat% 48000000030206,prismNat% 48000000030207,prismNat% 48000000030208,prismNat% 48000000030209]
def mass_2_187_210 : Int := Stream.word (prismNat% 48001032187210)
theorem proved_2_187_210 : Run g2 (trace g2 (zeros base)) base cols_2_187_210 mass_2_187_210 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_187_210
end
end Thomson.Prism.Route.B3.Side48
