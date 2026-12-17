import PrismWalk094
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w5_9 : walk frozen 4 9 (add frozen (add frozen empty 5) 9) = true := by decide +kernel
theorem w5_10 : walk frozen 4 10 (add frozen (add frozen empty 5) 10) = true := by decide +kernel
end Thomson.Prism.Route
