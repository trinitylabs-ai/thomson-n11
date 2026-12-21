import C725Price
import C725Reduce
import Cold725TripleData

namespace Thomson.R731.Sq.Cold725
open Thomson.Radix Thomson.Radix.Collection
set_option maxRecDepth 45000
set_option maxHeartbeats 34000000

def tList := [lower, colT, negA univRow]
theorem tCheck : fine 1644189341997265782979145436805818397112924110848000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 48054 tList := by decide +kernel
#print axioms tCheck
end Thomson.R731.Sq.Cold725
