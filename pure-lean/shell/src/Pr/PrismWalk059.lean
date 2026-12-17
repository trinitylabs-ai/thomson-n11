import PrismWalk058
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w2_5_6 : walk frozen 3 6 (add frozen (add frozen (add frozen empty 2) 5) 6) = true := by decide +kernel
theorem w2_5_7 : walk frozen 3 7 (add frozen (add frozen (add frozen empty 2) 5) 7) = true := by decide +kernel
theorem w2_5_8 : walk frozen 3 8 (add frozen (add frozen (add frozen empty 2) 5) 8) = true := by decide +kernel
theorem w2_5_9 : walk frozen 3 9 (add frozen (add frozen (add frozen empty 2) 5) 9) = true := by decide +kernel
end Thomson.Prism.Route
