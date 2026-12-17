import PrismWalk082
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w4_5_10 : walk frozen 3 10 (add frozen (add frozen (add frozen empty 4) 5) 10) = true := by decide +kernel
theorem w4_5_11 : walk frozen 3 11 (add frozen (add frozen (add frozen empty 4) 5) 11) = true := by decide +kernel
theorem w4_5_12 : walk frozen 3 12 (add frozen (add frozen (add frozen empty 4) 5) 12) = true := by decide +kernel
theorem w4_5_13 : walk frozen 3 13 (add frozen (add frozen (add frozen empty 4) 5) 13) = true := by decide +kernel
theorem w4_5_14 : walk frozen 3 14 (add frozen (add frozen (add frozen empty 4) 5) 14) = true := by decide +kernel
theorem w4_5_15 : walk frozen 3 15 (add frozen (add frozen (add frozen empty 4) 5) 15) = true := by decide +kernel
theorem w4_5_16 : walk frozen 3 16 (add frozen (add frozen (add frozen empty 4) 5) 16) = true := by decide +kernel
theorem w4_5_17 : walk frozen 3 17 (add frozen (add frozen (add frozen empty 4) 5) 17) = true := by decide +kernel
theorem w4_5_18 : walk frozen 3 18 (add frozen (add frozen (add frozen empty 4) 5) 18) = true := by decide +kernel
theorem w4_5_19 : walk frozen 3 19 (add frozen (add frozen (add frozen empty 4) 5) 19) = true := by decide +kernel
theorem w4_5 : walk frozen 4 5 (add frozen (add frozen empty 4) 5) = true := done (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (zero 5 3 (add frozen (add frozen empty 4) 5)) w4_5_5) w4_5_6) w4_5_7) w4_5_8) w4_5_9) w4_5_10) w4_5_11) w4_5_12) w4_5_13) w4_5_14) w4_5_15) w4_5_16) w4_5_17) w4_5_18) w4_5_19)
theorem w4_6_6 : walk frozen 3 6 (add frozen (add frozen (add frozen empty 4) 6) 6) = true := by decide +kernel
theorem w4_6_7 : walk frozen 3 7 (add frozen (add frozen (add frozen empty 4) 6) 7) = true := by decide +kernel
end Thomson.Prism.Route
