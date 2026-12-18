import S2Price
import S2Reduce
import S2T24Data
namespace Thomson.R731.Sq
open Thomson.Radix Thomson.Radix.Collection
set_option maxRecDepth 45000
set_option maxHeartbeats 26000000

def tList := [lower, t24, cost, negA univRow]
theorem tCheck : debit 386510789363699879607567008734721846010883860332544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 19 tList := by decide +kernel
#print axioms tCheck
end Thomson.R731.Sq
