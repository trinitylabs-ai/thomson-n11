import PrismLayout4
import PrismNarrow
namespace Thomson.Prism.Route.B4.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_0_30 : List Nat := [prismNat% 73000000040000,prismNat% 73000000040001,prismNat% 73000000040002,prismNat% 73000000040003,prismNat% 73000000040004,prismNat% 73000000040005,prismNat% 73000000040006,prismNat% 73000000040007,prismNat% 73000000040008,prismNat% 73000000040009,prismNat% 73000000040010,prismNat% 73000000040011,prismNat% 73000000040012,prismNat% 73000000040013,prismNat% 73000000040014,prismNat% 73000000040015,prismNat% 73000000040016,prismNat% 73000000040017,prismNat% 73000000040018,prismNat% 73000000040019,prismNat% 73000000040020,prismNat% 73000000040021,prismNat% 73000000040022,prismNat% 73000000040023,prismNat% 73000000040024,prismNat% 73000000040025,prismNat% 73000000040026,prismNat% 73000000040027,prismNat% 73000000040028,prismNat% 73000000040029]
def mass_2_0_30 : Int := Stream.word (prismNat% 73001042000030)
theorem proved_2_0_30 : Run g2 (trace g2 (zeros base)) base cols_2_0_30 mass_2_0_30 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_0_30
end
end Thomson.Prism.Route.B4.Side73
