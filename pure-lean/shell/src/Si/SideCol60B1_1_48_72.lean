import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_48_72 : List Nat := [prismNat% 60000000010048,prismNat% 60000000010049,prismNat% 60000000010050,prismNat% 60000000010051,prismNat% 60000000010052,prismNat% 60000000010053,prismNat% 60000000010054,prismNat% 60000000010055,prismNat% 60000000010056,prismNat% 60000000010057,prismNat% 60000000010058,prismNat% 60000000010059,prismNat% 60000000010060,prismNat% 60000000010061,prismNat% 60000000010062,prismNat% 60000000010063,prismNat% 60000000010064,prismNat% 60000000010065,prismNat% 60000000010066,prismNat% 60000000010067,prismNat% 60000000010068,prismNat% 60000000010069,prismNat% 60000000010070,prismNat% 60000000010071]
def mass_1_48_72 : Int := Stream.word (prismNat% 60001011048072)
theorem proved_1_48_72 : Run g1 (trace g1 (zeros base)) base cols_1_48_72 mass_1_48_72 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_48_72
end
end Thomson.Prism.Route.B1.Side60
