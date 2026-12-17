import PrismWalk046
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w1_9 : walk frozen 4 9 (add frozen (add frozen empty 1) 9) = true := by decide +kernel
theorem w1_10 : walk frozen 4 10 (add frozen (add frozen empty 1) 10) = true := by decide +kernel
end Thomson.Prism.Route
