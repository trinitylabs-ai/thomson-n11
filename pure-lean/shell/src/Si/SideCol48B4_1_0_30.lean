import PrismLayout4
import PrismNarrow
namespace Thomson.Prism.Route.B4.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_30 : List Nat := [prismNat% 48000000040000,prismNat% 48000000040001,prismNat% 48000000040002,prismNat% 48000000040003,prismNat% 48000000040004,prismNat% 48000000040005,prismNat% 48000000040006,prismNat% 48000000040007,prismNat% 48000000040008,prismNat% 48000000040009,prismNat% 48000000040010,prismNat% 48000000040011,prismNat% 48000000040012,prismNat% 48000000040013,prismNat% 48000000040014,prismNat% 48000000040015,prismNat% 48000000040016,prismNat% 48000000040017,prismNat% 48000000040018,prismNat% 48000000040019,prismNat% 48000000040020,prismNat% 48000000040021,prismNat% 48000000040022,prismNat% 48000000040023,prismNat% 48000000040024,prismNat% 48000000040025,prismNat% 48000000040026,prismNat% 48000000040027,prismNat% 48000000040028,prismNat% 48000000040029]
def mass_1_0_30 : Int := Stream.word (prismNat% 48001041000030)
theorem proved_1_0_30 : Run g1 (trace g1 (zeros base)) base cols_1_0_30 mass_1_0_30 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_0_30
end
end Thomson.Prism.Route.B4.Side48
