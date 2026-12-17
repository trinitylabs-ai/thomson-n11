import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_2_288_32 : List Nat := [x288,x289,x290,x291,x292,x293,x294,x295,x296,x297,x298,x299,x300,x301,x302,x303,x304,x305,x306,x307,x308,x309,x310,x311,x312,x313,x314,x315,x316,x317,x318,x319]
def target_2_288_32 : Int := Stream.word (prismNat% 4320220288)
theorem proof_2_288_32 : Run g2 (trace g2 (zeros base)) base xs_2_288_32 target_2_288_32 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_2_288_32
end
end Thomson.Prism.Route.B2
