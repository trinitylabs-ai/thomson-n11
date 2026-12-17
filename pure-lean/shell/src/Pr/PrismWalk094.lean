import PrismWalk093
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w5_8 : walk frozen 4 8 (add frozen (add frozen empty 5) 8) = true := by decide +kernel
end Thomson.Prism.Route
