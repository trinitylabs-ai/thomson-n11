import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_46_69 : List Nat := [prismNat% 67000000030046,prismNat% 67000000030047,prismNat% 67000000030048,prismNat% 67000000030049,prismNat% 67000000030050,prismNat% 67000000030051,prismNat% 67000000030052,prismNat% 67000000030053,prismNat% 67000000030054,prismNat% 67000000030055,prismNat% 67000000030056,prismNat% 67000000030057,prismNat% 67000000030058,prismNat% 67000000030059,prismNat% 67000000030060,prismNat% 67000000030061,prismNat% 67000000030062,prismNat% 67000000030063,prismNat% 67000000030064,prismNat% 67000000030065,prismNat% 67000000030066,prismNat% 67000000030067,prismNat% 67000000030068]
def mass_2_46_69 : Int := Stream.word (prismNat% 67001032046069)
theorem proved_2_46_69 : Run g2 (trace g2 (zeros base)) base cols_2_46_69 mass_2_46_69 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_46_69
end
end Thomson.Prism.Route.B3.Side67
