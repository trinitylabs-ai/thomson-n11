import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_46_69 : List Nat := [prismNat% 60000000030046,prismNat% 60000000030047,prismNat% 60000000030048,prismNat% 60000000030049,prismNat% 60000000030050,prismNat% 60000000030051,prismNat% 60000000030052,prismNat% 60000000030053,prismNat% 60000000030054,prismNat% 60000000030055,prismNat% 60000000030056,prismNat% 60000000030057,prismNat% 60000000030058,prismNat% 60000000030059,prismNat% 60000000030060,prismNat% 60000000030061,prismNat% 60000000030062,prismNat% 60000000030063,prismNat% 60000000030064,prismNat% 60000000030065,prismNat% 60000000030066,prismNat% 60000000030067,prismNat% 60000000030068]
def mass_1_46_69 : Int := Stream.word (prismNat% 60001031046069)
theorem proved_1_46_69 : Run g1 (trace g1 (zeros base)) base cols_1_46_69 mass_1_46_69 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_46_69
end
end Thomson.Prism.Route.B3.Side60
