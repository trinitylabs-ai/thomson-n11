import PrismWalk108
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w9_9 : walk frozen 4 9 (add frozen (add frozen empty 9) 9) = true := by decide +kernel
theorem w9_10 : walk frozen 4 10 (add frozen (add frozen empty 9) 10) = true := by decide +kernel
end Thomson.Prism.Route
