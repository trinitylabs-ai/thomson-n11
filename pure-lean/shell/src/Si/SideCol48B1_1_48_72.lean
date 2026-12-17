import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_48_72 : List Nat := [prismNat% 48000000010048,prismNat% 48000000010049,prismNat% 48000000010050,prismNat% 48000000010051,prismNat% 48000000010052,prismNat% 48000000010053,prismNat% 48000000010054,prismNat% 48000000010055,prismNat% 48000000010056,prismNat% 48000000010057,prismNat% 48000000010058,prismNat% 48000000010059,prismNat% 48000000010060,prismNat% 48000000010061,prismNat% 48000000010062,prismNat% 48000000010063,prismNat% 48000000010064,prismNat% 48000000010065,prismNat% 48000000010066,prismNat% 48000000010067,prismNat% 48000000010068,prismNat% 48000000010069,prismNat% 48000000010070,prismNat% 48000000010071]
def mass_1_48_72 : Int := Stream.word (prismNat% 48001011048072)
theorem proved_1_48_72 : Run g1 (trace g1 (zeros base)) base cols_1_48_72 mass_1_48_72 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_48_72
end
end Thomson.Prism.Route.B1.Side48
