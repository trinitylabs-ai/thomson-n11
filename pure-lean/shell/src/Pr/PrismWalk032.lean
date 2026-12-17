import PrismWalk031
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w1_2_2 : walk frozen 3 2 (add frozen (add frozen (add frozen empty 1) 2) 2) = true := by decide +kernel
end Thomson.Prism.Route
