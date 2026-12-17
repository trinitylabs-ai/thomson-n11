import PrismLayout7
import PrismNarrow
namespace Thomson.Prism.Route.B7.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_24_49 : List Nat := [prismNat% 60000000070024,prismNat% 60000000070025,prismNat% 60000000070026,prismNat% 60000000070027,prismNat% 60000000070028,prismNat% 60000000070029,prismNat% 60000000070030,prismNat% 60000000070031,prismNat% 60000000070032,prismNat% 60000000070033,prismNat% 60000000070034,prismNat% 60000000070035,prismNat% 60000000070036,prismNat% 60000000070037,prismNat% 60000000070038,prismNat% 60000000070039,prismNat% 60000000070040,prismNat% 60000000070041,prismNat% 60000000070042,prismNat% 60000000070043,prismNat% 60000000070044,prismNat% 60000000070045,prismNat% 60000000070046,prismNat% 60000000070047,prismNat% 60000000070048]
def mass_0_24_49 : Int := Stream.word (prismNat% 60001070024049)
theorem proved_0_24_49 : Run g0 (trace g0 (zeros base)) base cols_0_24_49 mass_0_24_49 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_24_49
end
end Thomson.Prism.Route.B7.Side60
