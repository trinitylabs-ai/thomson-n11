import PairModelRestRaw
import PairModelWireRaw
import Price10B
import Price11B
import Price12B
namespace Thomson.Radix.Rest
open Collection Wire Unseen
set_option maxHeartbeats 6400000
set_option maxRecDepth 12400
theorem equals10 : matched key10 F10 C10 U10.untouched := by decide +kernel
theorem take10 : packed key10 f10 g10 v10 wv10 U10.remaining := by decide +kernel
#print axioms take10
theorem equals11 : matched key11 F11 C11 U11.untouched := by decide +kernel
theorem take11 : packed key11 f11 g11 v11 wv11 U11.remaining := by decide +kernel
#print axioms take11
theorem equals12 : matched key12 F12 C12 U12.untouched := by decide +kernel
theorem take12 : packed key12 f12 g12 v12 wv12 U12.remaining := by decide +kernel
#print axioms take12
end Thomson.Radix.Rest
