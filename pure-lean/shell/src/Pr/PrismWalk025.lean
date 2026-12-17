import PrismWalk024
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w0_9 : walk frozen 4 9 (add frozen (add frozen empty 0) 9) = true := by decide +kernel
theorem w0_10 : walk frozen 4 10 (add frozen (add frozen empty 0) 10) = true := by decide +kernel
end Thomson.Prism.Route
