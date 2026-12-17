import PrismWalk110
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w10_10 : walk frozen 4 10 (add frozen (add frozen empty 10) 10) = true := by decide +kernel
theorem w10_11 : walk frozen 4 11 (add frozen (add frozen empty 10) 11) = true := by decide +kernel
theorem w10_12 : walk frozen 4 12 (add frozen (add frozen empty 10) 12) = true := by decide +kernel
theorem w10_13 : walk frozen 4 13 (add frozen (add frozen empty 10) 13) = true := by decide +kernel
end Thomson.Prism.Route
