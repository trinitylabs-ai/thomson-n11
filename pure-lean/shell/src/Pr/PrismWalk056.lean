import PrismWalk055
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w2_4_4 : walk frozen 3 4 (add frozen (add frozen (add frozen empty 2) 4) 4) = true := by decide +kernel
theorem w2_4_5 : walk frozen 3 5 (add frozen (add frozen (add frozen empty 2) 4) 5) = true := by decide +kernel
end Thomson.Prism.Route
