import PrismLayout5
import PrismNarrow
namespace Thomson.Prism.Route.B5.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_0_25 : List Nat := [prismNat% 60000000050000,prismNat% 60000000050001,prismNat% 60000000050002,prismNat% 60000000050003,prismNat% 60000000050004,prismNat% 60000000050005,prismNat% 60000000050006,prismNat% 60000000050007,prismNat% 60000000050008,prismNat% 60000000050009,prismNat% 60000000050010,prismNat% 60000000050011,prismNat% 60000000050012,prismNat% 60000000050013,prismNat% 60000000050014,prismNat% 60000000050015,prismNat% 60000000050016,prismNat% 60000000050017,prismNat% 60000000050018,prismNat% 60000000050019,prismNat% 60000000050020,prismNat% 60000000050021,prismNat% 60000000050022,prismNat% 60000000050023,prismNat% 60000000050024]
def mass_2_0_25 : Int := Stream.word (prismNat% 60001052000025)
theorem proved_2_0_25 : Run g2 (trace g2 (zeros base)) base cols_2_0_25 mass_2_0_25 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_0_25
end
end Thomson.Prism.Route.B5.Side60
