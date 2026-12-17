import PrismWalk090
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w5_6_6 : walk frozen 3 6 (add frozen (add frozen (add frozen empty 5) 6) 6) = true := by decide +kernel
theorem w5_6_7 : walk frozen 3 7 (add frozen (add frozen (add frozen empty 5) 6) 7) = true := by decide +kernel
theorem w5_6_8 : walk frozen 3 8 (add frozen (add frozen (add frozen empty 5) 6) 8) = true := by decide +kernel
theorem w5_6_9 : walk frozen 3 9 (add frozen (add frozen (add frozen empty 5) 6) 9) = true := by decide +kernel
end Thomson.Prism.Route
