import PrismLayout4
import PrismNarrow
namespace Thomson.Prism.Route.B4.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_30_60 : List Nat := [prismNat% 73000000040030,prismNat% 73000000040031,prismNat% 73000000040032,prismNat% 73000000040033,prismNat% 73000000040034,prismNat% 73000000040035,prismNat% 73000000040036,prismNat% 73000000040037,prismNat% 73000000040038,prismNat% 73000000040039,prismNat% 73000000040040,prismNat% 73000000040041,prismNat% 73000000040042,prismNat% 73000000040043,prismNat% 73000000040044,prismNat% 73000000040045,prismNat% 73000000040046,prismNat% 73000000040047,prismNat% 73000000040048,prismNat% 73000000040049,prismNat% 73000000040050,prismNat% 73000000040051,prismNat% 73000000040052,prismNat% 73000000040053,prismNat% 73000000040054,prismNat% 73000000040055,prismNat% 73000000040056,prismNat% 73000000040057,prismNat% 73000000040058,prismNat% 73000000040059]
def mass_2_30_60 : Int := Stream.word (prismNat% 73001042030060)
theorem proved_2_30_60 : Run g2 (trace g2 (zeros base)) base cols_2_30_60 mass_2_30_60 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_30_60
end
end Thomson.Prism.Route.B4.Side73
