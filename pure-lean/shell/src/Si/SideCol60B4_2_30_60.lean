import PrismLayout4
import PrismNarrow
namespace Thomson.Prism.Route.B4.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_30_60 : List Nat := [prismNat% 60000000040030,prismNat% 60000000040031,prismNat% 60000000040032,prismNat% 60000000040033,prismNat% 60000000040034,prismNat% 60000000040035,prismNat% 60000000040036,prismNat% 60000000040037,prismNat% 60000000040038,prismNat% 60000000040039,prismNat% 60000000040040,prismNat% 60000000040041,prismNat% 60000000040042,prismNat% 60000000040043,prismNat% 60000000040044,prismNat% 60000000040045,prismNat% 60000000040046,prismNat% 60000000040047,prismNat% 60000000040048,prismNat% 60000000040049,prismNat% 60000000040050,prismNat% 60000000040051,prismNat% 60000000040052,prismNat% 60000000040053,prismNat% 60000000040054,prismNat% 60000000040055,prismNat% 60000000040056,prismNat% 60000000040057,prismNat% 60000000040058,prismNat% 60000000040059]
def mass_2_30_60 : Int := Stream.word (prismNat% 60001042030060)
theorem proved_2_30_60 : Run g2 (trace g2 (zeros base)) base cols_2_30_60 mass_2_30_60 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_30_60
end
end Thomson.Prism.Route.B4.Side60
