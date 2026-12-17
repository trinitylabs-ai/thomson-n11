import PrismLayout4
import PrismNarrow
namespace Thomson.Prism.Route.B4.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_0_30 : List Nat := [prismNat% 64000000040000,prismNat% 64000000040001,prismNat% 64000000040002,prismNat% 64000000040003,prismNat% 64000000040004,prismNat% 64000000040005,prismNat% 64000000040006,prismNat% 64000000040007,prismNat% 64000000040008,prismNat% 64000000040009,prismNat% 64000000040010,prismNat% 64000000040011,prismNat% 64000000040012,prismNat% 64000000040013,prismNat% 64000000040014,prismNat% 64000000040015,prismNat% 64000000040016,prismNat% 64000000040017,prismNat% 64000000040018,prismNat% 64000000040019,prismNat% 64000000040020,prismNat% 64000000040021,prismNat% 64000000040022,prismNat% 64000000040023,prismNat% 64000000040024,prismNat% 64000000040025,prismNat% 64000000040026,prismNat% 64000000040027,prismNat% 64000000040028,prismNat% 64000000040029]
def mass_0_0_30 : Int := Stream.word (prismNat% 64001040000030)
theorem proved_0_0_30 : Run g0 (trace g0 (zeros base)) base cols_0_0_30 mass_0_0_30 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_0_30
end
end Thomson.Prism.Route.B4.Side64
