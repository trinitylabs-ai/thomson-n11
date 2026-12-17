import PrismWalk111
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w10_14 : walk frozen 4 14 (add frozen (add frozen empty 10) 14) = true := by decide +kernel
theorem w10_15 : walk frozen 4 15 (add frozen (add frozen empty 10) 15) = true := by decide +kernel
theorem w10_16 : walk frozen 4 16 (add frozen (add frozen empty 10) 16) = true := by decide +kernel
theorem w10_17 : walk frozen 4 17 (add frozen (add frozen empty 10) 17) = true := by decide +kernel
theorem w10_18 : walk frozen 4 18 (add frozen (add frozen empty 10) 18) = true := by decide +kernel
theorem w10_19 : walk frozen 4 19 (add frozen (add frozen empty 10) 19) = true := by decide +kernel
theorem w10 : walk frozen 5 10 (add frozen empty 10) = true := done (more (more (more (more (more (more (more (more (more (more (zero 10 4 (add frozen empty 10)) w10_10) w10_11) w10_12) w10_13) w10_14) w10_15) w10_16) w10_17) w10_18) w10_19)
theorem w11 : walk frozen 5 11 (add frozen empty 11) = true := by decide +kernel
end Thomson.Prism.Route
