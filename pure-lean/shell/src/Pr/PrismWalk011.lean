import PrismWalk010
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w0_2_3 : walk frozen 3 3 (add frozen (add frozen (add frozen empty 0) 2) 3) = true := by decide +kernel
theorem w0_2_4 : walk frozen 3 4 (add frozen (add frozen (add frozen empty 0) 2) 4) = true := by decide +kernel
end Thomson.Prism.Route
