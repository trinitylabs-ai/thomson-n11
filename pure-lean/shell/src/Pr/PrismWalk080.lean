import PrismWalk079
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w4_4_6 : walk frozen 3 6 (add frozen (add frozen (add frozen empty 4) 4) 6) = true := by decide +kernel
theorem w4_4_7 : walk frozen 3 7 (add frozen (add frozen (add frozen empty 4) 4) 7) = true := by decide +kernel
theorem w4_4_8 : walk frozen 3 8 (add frozen (add frozen (add frozen empty 4) 4) 8) = true := by decide +kernel
theorem w4_4_9 : walk frozen 3 9 (add frozen (add frozen (add frozen empty 4) 4) 9) = true := by decide +kernel
end Thomson.Prism.Route
