import PrismWalk
import PrismTrial
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w0_0_0 : walk frozen 3 0 (add frozen (add frozen (add frozen empty 0) 0) 0) = true := box_0_0_0
theorem w0_0_1 : walk frozen 3 1 (add frozen (add frozen (add frozen empty 0) 0) 1) = true := by decide +kernel
end Thomson.Prism.Route
