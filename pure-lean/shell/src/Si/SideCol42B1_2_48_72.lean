import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_48_72 : List Nat := [prismNat% 42000000010048,prismNat% 42000000010049,prismNat% 42000000010050,prismNat% 42000000010051,prismNat% 42000000010052,prismNat% 42000000010053,prismNat% 42000000010054,prismNat% 42000000010055,prismNat% 42000000010056,prismNat% 42000000010057,prismNat% 42000000010058,prismNat% 42000000010059,prismNat% 42000000010060,prismNat% 42000000010061,prismNat% 42000000010062,prismNat% 42000000010063,prismNat% 42000000010064,prismNat% 42000000010065,prismNat% 42000000010066,prismNat% 42000000010067,prismNat% 42000000010068,prismNat% 42000000010069,prismNat% 42000000010070,prismNat% 42000000010071]
def mass_2_48_72 : Int := Stream.word (prismNat% 42001012048072)
theorem proved_2_48_72 : Run g2 (trace g2 (zeros base)) base cols_2_48_72 mass_2_48_72 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_48_72
end
end Thomson.Prism.Route.B1.Side42
