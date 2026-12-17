import PrismWalk037
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w1_3_8 : walk frozen 3 8 (add frozen (add frozen (add frozen empty 1) 3) 8) = true := by decide +kernel
theorem w1_3_9 : walk frozen 3 9 (add frozen (add frozen (add frozen empty 1) 3) 9) = true := by decide +kernel
theorem w1_3_10 : walk frozen 3 10 (add frozen (add frozen (add frozen empty 1) 3) 10) = true := by decide +kernel
theorem w1_3_11 : walk frozen 3 11 (add frozen (add frozen (add frozen empty 1) 3) 11) = true := by decide +kernel
theorem w1_3_12 : walk frozen 3 12 (add frozen (add frozen (add frozen empty 1) 3) 12) = true := by decide +kernel
theorem w1_3_13 : walk frozen 3 13 (add frozen (add frozen (add frozen empty 1) 3) 13) = true := by decide +kernel
theorem w1_3_14 : walk frozen 3 14 (add frozen (add frozen (add frozen empty 1) 3) 14) = true := by decide +kernel
theorem w1_3_15 : walk frozen 3 15 (add frozen (add frozen (add frozen empty 1) 3) 15) = true := by decide +kernel
theorem w1_3_16 : walk frozen 3 16 (add frozen (add frozen (add frozen empty 1) 3) 16) = true := by decide +kernel
theorem w1_3_17 : walk frozen 3 17 (add frozen (add frozen (add frozen empty 1) 3) 17) = true := by decide +kernel
theorem w1_3_18 : walk frozen 3 18 (add frozen (add frozen (add frozen empty 1) 3) 18) = true := by decide +kernel
theorem w1_3_19 : walk frozen 3 19 (add frozen (add frozen (add frozen empty 1) 3) 19) = true := by decide +kernel
theorem w1_3 : walk frozen 4 3 (add frozen (add frozen empty 1) 3) = true := done (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (zero 3 3 (add frozen (add frozen empty 1) 3)) w1_3_3) w1_3_4) w1_3_5) w1_3_6) w1_3_7) w1_3_8) w1_3_9) w1_3_10) w1_3_11) w1_3_12) w1_3_13) w1_3_14) w1_3_15) w1_3_16) w1_3_17) w1_3_18) w1_3_19)
end Thomson.Prism.Route
