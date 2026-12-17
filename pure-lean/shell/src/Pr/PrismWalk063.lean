import PrismWalk062
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w2_8 : walk frozen 4 8 (add frozen (add frozen empty 2) 8) = true := by decide +kernel
end Thomson.Prism.Route
