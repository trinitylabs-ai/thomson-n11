import PrismWalk038
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w1_4_4 : walk frozen 3 4 (add frozen (add frozen (add frozen empty 1) 4) 4) = true := by decide +kernel
theorem w1_4_5 : walk frozen 3 5 (add frozen (add frozen (add frozen empty 1) 4) 5) = true := by decide +kernel
end Thomson.Prism.Route
