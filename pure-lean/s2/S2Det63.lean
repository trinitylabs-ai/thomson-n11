import S2Det31
import S2Det62
import S2DetArm
namespace Thomson.R731.Sq
open Thomson.Radix Thomson.Radix.Ideal
open Thomson.Radix.Collection
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
theorem price62 : agrees (join 8192 v30 v61) detArm.2 := by decide +kernel
theorem q62 : Built detArm.2 := .add _ q30 q61 price62
theorem finalPrice : Built detArm.2 := q62
#print axioms finalPrice
end Thomson.R731.Sq
