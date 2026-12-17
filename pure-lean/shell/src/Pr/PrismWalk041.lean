import PrismWalk040
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w1_4_10 : walk frozen 3 10 (add frozen (add frozen (add frozen empty 1) 4) 10) = true := by decide +kernel
theorem w1_4_11 : walk frozen 3 11 (add frozen (add frozen (add frozen empty 1) 4) 11) = true := by decide +kernel
theorem w1_4_12 : walk frozen 3 12 (add frozen (add frozen (add frozen empty 1) 4) 12) = true := by decide +kernel
theorem w1_4_13 : walk frozen 3 13 (add frozen (add frozen (add frozen empty 1) 4) 13) = true := by decide +kernel
theorem w1_4_14 : walk frozen 3 14 (add frozen (add frozen (add frozen empty 1) 4) 14) = true := by decide +kernel
theorem w1_4_15 : walk frozen 3 15 (add frozen (add frozen (add frozen empty 1) 4) 15) = true := by decide +kernel
theorem w1_4_16 : walk frozen 3 16 (add frozen (add frozen (add frozen empty 1) 4) 16) = true := by decide +kernel
theorem w1_4_17 : walk frozen 3 17 (add frozen (add frozen (add frozen empty 1) 4) 17) = true := by decide +kernel
theorem w1_4_18 : walk frozen 3 18 (add frozen (add frozen (add frozen empty 1) 4) 18) = true := by decide +kernel
theorem w1_4_19 : walk frozen 3 19 (add frozen (add frozen (add frozen empty 1) 4) 19) = true := by decide +kernel
theorem w1_4 : walk frozen 4 4 (add frozen (add frozen empty 1) 4) = true := done (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (zero 4 3 (add frozen (add frozen empty 1) 4)) w1_4_4) w1_4_5) w1_4_6) w1_4_7) w1_4_8) w1_4_9) w1_4_10) w1_4_11) w1_4_12) w1_4_13) w1_4_14) w1_4_15) w1_4_16) w1_4_17) w1_4_18) w1_4_19)
theorem w1_5_5 : walk frozen 3 5 (add frozen (add frozen (add frozen empty 1) 5) 5) = true := by decide +kernel
end Thomson.Prism.Route
