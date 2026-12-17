import PrismWalk035
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w1_3_3 : walk frozen 3 3 (add frozen (add frozen (add frozen empty 1) 3) 3) = true := by decide +kernel
theorem w1_3_4 : walk frozen 3 4 (add frozen (add frozen (add frozen empty 1) 3) 4) = true := by decide +kernel
end Thomson.Prism.Route
