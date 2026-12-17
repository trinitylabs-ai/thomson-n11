import PrismLayout7
import PrismNarrow
namespace Thomson.Prism.Route.B7.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_24_49 : List Nat := [prismNat% 64000000070024,prismNat% 64000000070025,prismNat% 64000000070026,prismNat% 64000000070027,prismNat% 64000000070028,prismNat% 64000000070029,prismNat% 64000000070030,prismNat% 64000000070031,prismNat% 64000000070032,prismNat% 64000000070033,prismNat% 64000000070034,prismNat% 64000000070035,prismNat% 64000000070036,prismNat% 64000000070037,prismNat% 64000000070038,prismNat% 64000000070039,prismNat% 64000000070040,prismNat% 64000000070041,prismNat% 64000000070042,prismNat% 64000000070043,prismNat% 64000000070044,prismNat% 64000000070045,prismNat% 64000000070046,prismNat% 64000000070047,prismNat% 64000000070048]
def mass_1_24_49 : Int := Stream.word (prismNat% 64001071024049)
theorem proved_1_24_49 : Run g1 (trace g1 (zeros base)) base cols_1_24_49 mass_1_24_49 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_24_49
end
end Thomson.Prism.Route.B7.Side64
