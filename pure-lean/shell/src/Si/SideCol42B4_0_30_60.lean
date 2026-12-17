import PrismLayout4
import PrismNarrow
namespace Thomson.Prism.Route.B4.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_30_60 : List Nat := [prismNat% 42000000040030,prismNat% 42000000040031,prismNat% 42000000040032,prismNat% 42000000040033,prismNat% 42000000040034,prismNat% 42000000040035,prismNat% 42000000040036,prismNat% 42000000040037,prismNat% 42000000040038,prismNat% 42000000040039,prismNat% 42000000040040,prismNat% 42000000040041,prismNat% 42000000040042,prismNat% 42000000040043,prismNat% 42000000040044,prismNat% 42000000040045,prismNat% 42000000040046,prismNat% 42000000040047,prismNat% 42000000040048,prismNat% 42000000040049,prismNat% 42000000040050,prismNat% 42000000040051,prismNat% 42000000040052,prismNat% 42000000040053,prismNat% 42000000040054,prismNat% 42000000040055,prismNat% 42000000040056,prismNat% 42000000040057,prismNat% 42000000040058,prismNat% 42000000040059]
def mass_0_30_60 : Int := Stream.word (prismNat% 42001040030060)
theorem proved_0_30_60 : Run g0 (trace g0 (zeros base)) base cols_0_30_60 mass_0_30_60 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_30_60
end
end Thomson.Prism.Route.B4.Side42
