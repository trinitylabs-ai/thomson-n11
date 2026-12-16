import Scalar
namespace Thomson.Price13.Poly.Rows
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem row0 : valid 0 (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))) = true := by decide +kernel
#print axioms row0
theorem row1 : valid 1 (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf))))))))) = true := by decide +kernel
#print axioms row1
theorem row2 : valid 2 (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf)) .leaf)) = true := by decide +kernel
#print axioms row2
end Thomson.Price13.Poly.Rows
