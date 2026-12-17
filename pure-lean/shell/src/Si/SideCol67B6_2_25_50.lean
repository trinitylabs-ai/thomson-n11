import PrismLayout6
import PrismNarrow
namespace Thomson.Prism.Route.B6.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_25_50 : List Nat := [prismNat% 67000000060025,prismNat% 67000000060026,prismNat% 67000000060027,prismNat% 67000000060028,prismNat% 67000000060029,prismNat% 67000000060030,prismNat% 67000000060031,prismNat% 67000000060032,prismNat% 67000000060033,prismNat% 67000000060034,prismNat% 67000000060035,prismNat% 67000000060036,prismNat% 67000000060037,prismNat% 67000000060038,prismNat% 67000000060039,prismNat% 67000000060040,prismNat% 67000000060041,prismNat% 67000000060042,prismNat% 67000000060043,prismNat% 67000000060044,prismNat% 67000000060045,prismNat% 67000000060046,prismNat% 67000000060047,prismNat% 67000000060048,prismNat% 67000000060049]
def mass_2_25_50 : Int := Stream.word (prismNat% 67001062025050)
theorem proved_2_25_50 : Run g2 (trace g2 (zeros base)) base cols_2_25_50 mass_2_25_50 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_25_50
end
end Thomson.Prism.Route.B6.Side67
