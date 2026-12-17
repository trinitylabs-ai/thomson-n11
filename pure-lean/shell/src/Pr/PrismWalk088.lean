import PrismWalk087
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w4_11 : walk frozen 4 11 (add frozen (add frozen empty 4) 11) = true := by decide +kernel
theorem w4_12 : walk frozen 4 12 (add frozen (add frozen empty 4) 12) = true := by decide +kernel
theorem w4_13 : walk frozen 4 13 (add frozen (add frozen empty 4) 13) = true := by decide +kernel
theorem w4_14 : walk frozen 4 14 (add frozen (add frozen empty 4) 14) = true := by decide +kernel
theorem w4_15 : walk frozen 4 15 (add frozen (add frozen empty 4) 15) = true := by decide +kernel
theorem w4_16 : walk frozen 4 16 (add frozen (add frozen empty 4) 16) = true := by decide +kernel
theorem w4_17 : walk frozen 4 17 (add frozen (add frozen empty 4) 17) = true := by decide +kernel
theorem w4_18 : walk frozen 4 18 (add frozen (add frozen empty 4) 18) = true := by decide +kernel
theorem w4_19 : walk frozen 4 19 (add frozen (add frozen empty 4) 19) = true := by decide +kernel
theorem w4 : walk frozen 5 4 (add frozen empty 4) = true := done (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (zero 4 4 (add frozen empty 4)) w4_4) w4_5) w4_6) w4_7) w4_8) w4_9) w4_10) w4_11) w4_12) w4_13) w4_14) w4_15) w4_16) w4_17) w4_18) w4_19)
end Thomson.Prism.Route
