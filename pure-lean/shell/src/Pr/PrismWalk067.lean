import PrismWalk066
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w3_3_5 : walk frozen 3 5 (add frozen (add frozen (add frozen empty 3) 3) 5) = true := by decide +kernel
theorem w3_3_6 : walk frozen 3 6 (add frozen (add frozen (add frozen empty 3) 3) 6) = true := by decide +kernel
theorem w3_3_7 : walk frozen 3 7 (add frozen (add frozen (add frozen empty 3) 3) 7) = true := by decide +kernel
end Thomson.Prism.Route
