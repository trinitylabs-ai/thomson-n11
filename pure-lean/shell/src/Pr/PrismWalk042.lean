import PrismWalk041
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w1_5_6 : walk frozen 3 6 (add frozen (add frozen (add frozen empty 1) 5) 6) = true := by decide +kernel
theorem w1_5_7 : walk frozen 3 7 (add frozen (add frozen (add frozen empty 1) 5) 7) = true := by decide +kernel
theorem w1_5_8 : walk frozen 3 8 (add frozen (add frozen (add frozen empty 1) 5) 8) = true := by decide +kernel
theorem w1_5_9 : walk frozen 3 9 (add frozen (add frozen (add frozen empty 1) 5) 9) = true := by decide +kernel
end Thomson.Prism.Route
