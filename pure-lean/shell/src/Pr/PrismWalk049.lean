import PrismWalk048
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w2_2_2 : walk frozen 3 2 (add frozen (add frozen (add frozen empty 2) 2) 2) = true := by decide +kernel
end Thomson.Prism.Route
