import PrismLayout5
import PrismNarrow
namespace Thomson.Prism.Route.B5.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_25 : List Nat := [prismNat% 48000000050000,prismNat% 48000000050001,prismNat% 48000000050002,prismNat% 48000000050003,prismNat% 48000000050004,prismNat% 48000000050005,prismNat% 48000000050006,prismNat% 48000000050007,prismNat% 48000000050008,prismNat% 48000000050009,prismNat% 48000000050010,prismNat% 48000000050011,prismNat% 48000000050012,prismNat% 48000000050013,prismNat% 48000000050014,prismNat% 48000000050015,prismNat% 48000000050016,prismNat% 48000000050017,prismNat% 48000000050018,prismNat% 48000000050019,prismNat% 48000000050020,prismNat% 48000000050021,prismNat% 48000000050022,prismNat% 48000000050023,prismNat% 48000000050024]
def mass_1_0_25 : Int := Stream.word (prismNat% 48001051000025)
theorem proved_1_0_25 : Run g1 (trace g1 (zeros base)) base cols_1_0_25 mass_1_0_25 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_0_25
end
end Thomson.Prism.Route.B5.Side48
