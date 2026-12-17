import PrismLayout4
import PrismNarrow
namespace Thomson.Prism.Route.B4.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_30 : List Nat := [prismNat% 42000000040000,prismNat% 42000000040001,prismNat% 42000000040002,prismNat% 42000000040003,prismNat% 42000000040004,prismNat% 42000000040005,prismNat% 42000000040006,prismNat% 42000000040007,prismNat% 42000000040008,prismNat% 42000000040009,prismNat% 42000000040010,prismNat% 42000000040011,prismNat% 42000000040012,prismNat% 42000000040013,prismNat% 42000000040014,prismNat% 42000000040015,prismNat% 42000000040016,prismNat% 42000000040017,prismNat% 42000000040018,prismNat% 42000000040019,prismNat% 42000000040020,prismNat% 42000000040021,prismNat% 42000000040022,prismNat% 42000000040023,prismNat% 42000000040024,prismNat% 42000000040025,prismNat% 42000000040026,prismNat% 42000000040027,prismNat% 42000000040028,prismNat% 42000000040029]
def mass_1_0_30 : Int := Stream.word (prismNat% 42001041000030)
theorem proved_1_0_30 : Run g1 (trace g1 (zeros base)) base cols_1_0_30 mass_1_0_30 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_0_30
end
end Thomson.Prism.Route.B4.Side42
