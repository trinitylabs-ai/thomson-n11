import PrismWalk075
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w3_8 : walk frozen 4 8 (add frozen (add frozen empty 3) 8) = true := by decide +kernel
end Thomson.Prism.Route
