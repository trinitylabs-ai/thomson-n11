import PrismWalk033
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w1_2_5 : walk frozen 3 5 (add frozen (add frozen (add frozen empty 1) 2) 5) = true := by decide +kernel
theorem w1_2_6 : walk frozen 3 6 (add frozen (add frozen (add frozen empty 1) 2) 6) = true := by decide +kernel
theorem w1_2_7 : walk frozen 3 7 (add frozen (add frozen (add frozen empty 1) 2) 7) = true := by decide +kernel
end Thomson.Prism.Route
