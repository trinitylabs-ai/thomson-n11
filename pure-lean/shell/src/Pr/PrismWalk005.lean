import PrismWalk004
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w0_1_1 : walk frozen 3 1 (add frozen (add frozen (add frozen empty 0) 1) 1) = true := by decide +kernel
end Thomson.Prism.Route
