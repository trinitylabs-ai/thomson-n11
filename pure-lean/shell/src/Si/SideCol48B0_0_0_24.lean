import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_0_24 : List Nat := [prismNat% 48000000000000,prismNat% 48000000000001,prismNat% 48000000000002,prismNat% 48000000000003,prismNat% 48000000000004,prismNat% 48000000000005,prismNat% 48000000000006,prismNat% 48000000000007,prismNat% 48000000000008,prismNat% 48000000000009,prismNat% 48000000000010,prismNat% 48000000000011,prismNat% 48000000000012,prismNat% 48000000000013,prismNat% 48000000000014,prismNat% 48000000000015,prismNat% 48000000000016,prismNat% 48000000000017,prismNat% 48000000000018,prismNat% 48000000000019,prismNat% 48000000000020,prismNat% 48000000000021,prismNat% 48000000000022,prismNat% 48000000000023]
def mass_0_0_24 : Int := Stream.word (prismNat% 48001000000024)
theorem proved_0_0_24 : Run g0 (trace g0 (zeros base)) base cols_0_0_24 mass_0_0_24 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_0_24
end
end Thomson.Prism.Route.B0.Side48
