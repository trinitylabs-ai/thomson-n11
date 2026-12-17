import PrismLayout4
import PrismNarrow
namespace Thomson.Prism.Route.B4.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_30_60 : List Nat := [prismNat% 48000000040030,prismNat% 48000000040031,prismNat% 48000000040032,prismNat% 48000000040033,prismNat% 48000000040034,prismNat% 48000000040035,prismNat% 48000000040036,prismNat% 48000000040037,prismNat% 48000000040038,prismNat% 48000000040039,prismNat% 48000000040040,prismNat% 48000000040041,prismNat% 48000000040042,prismNat% 48000000040043,prismNat% 48000000040044,prismNat% 48000000040045,prismNat% 48000000040046,prismNat% 48000000040047,prismNat% 48000000040048,prismNat% 48000000040049,prismNat% 48000000040050,prismNat% 48000000040051,prismNat% 48000000040052,prismNat% 48000000040053,prismNat% 48000000040054,prismNat% 48000000040055,prismNat% 48000000040056,prismNat% 48000000040057,prismNat% 48000000040058,prismNat% 48000000040059]
def mass_1_30_60 : Int := Stream.word (prismNat% 48001041030060)
theorem proved_1_30_60 : Run g1 (trace g1 (zeros base)) base cols_1_30_60 mass_1_30_60 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_30_60
end
end Thomson.Prism.Route.B4.Side48
