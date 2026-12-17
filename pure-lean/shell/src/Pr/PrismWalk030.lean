import PrismWalk029
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w1_1_5 : walk frozen 3 5 (add frozen (add frozen (add frozen empty 1) 1) 5) = true := by decide +kernel
theorem w1_1_6 : walk frozen 3 6 (add frozen (add frozen (add frozen empty 1) 1) 6) = true := by decide +kernel
theorem w1_1_7 : walk frozen 3 7 (add frozen (add frozen (add frozen empty 1) 1) 7) = true := by decide +kernel
end Thomson.Prism.Route
