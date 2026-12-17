import PrismLayout7
import PrismNarrow
namespace Thomson.Prism.Route.B7.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_24_49 : List Nat := [prismNat% 67000000070024,prismNat% 67000000070025,prismNat% 67000000070026,prismNat% 67000000070027,prismNat% 67000000070028,prismNat% 67000000070029,prismNat% 67000000070030,prismNat% 67000000070031,prismNat% 67000000070032,prismNat% 67000000070033,prismNat% 67000000070034,prismNat% 67000000070035,prismNat% 67000000070036,prismNat% 67000000070037,prismNat% 67000000070038,prismNat% 67000000070039,prismNat% 67000000070040,prismNat% 67000000070041,prismNat% 67000000070042,prismNat% 67000000070043,prismNat% 67000000070044,prismNat% 67000000070045,prismNat% 67000000070046,prismNat% 67000000070047,prismNat% 67000000070048]
def mass_1_24_49 : Int := Stream.word (prismNat% 67001071024049)
theorem proved_1_24_49 : Run g1 (trace g1 (zeros base)) base cols_1_24_49 mass_1_24_49 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_24_49
end
end Thomson.Prism.Route.B7.Side67
