import PrismLayout6
import PrismNarrow
namespace Thomson.Prism.Route.B6.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_25_50 : List Nat := [prismNat% 60000000060025,prismNat% 60000000060026,prismNat% 60000000060027,prismNat% 60000000060028,prismNat% 60000000060029,prismNat% 60000000060030,prismNat% 60000000060031,prismNat% 60000000060032,prismNat% 60000000060033,prismNat% 60000000060034,prismNat% 60000000060035,prismNat% 60000000060036,prismNat% 60000000060037,prismNat% 60000000060038,prismNat% 60000000060039,prismNat% 60000000060040,prismNat% 60000000060041,prismNat% 60000000060042,prismNat% 60000000060043,prismNat% 60000000060044,prismNat% 60000000060045,prismNat% 60000000060046,prismNat% 60000000060047,prismNat% 60000000060048,prismNat% 60000000060049]
def mass_1_25_50 : Int := Stream.word (prismNat% 60001061025050)
theorem proved_1_25_50 : Run g1 (trace g1 (zeros base)) base cols_1_25_50 mass_1_25_50 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_25_50
end
end Thomson.Prism.Route.B6.Side60
