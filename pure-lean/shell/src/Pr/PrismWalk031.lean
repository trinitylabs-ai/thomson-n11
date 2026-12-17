import PrismWalk030
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w1_1_8 : walk frozen 3 8 (add frozen (add frozen (add frozen empty 1) 1) 8) = true := by decide +kernel
theorem w1_1_9 : walk frozen 3 9 (add frozen (add frozen (add frozen empty 1) 1) 9) = true := by decide +kernel
theorem w1_1_10 : walk frozen 3 10 (add frozen (add frozen (add frozen empty 1) 1) 10) = true := by decide +kernel
theorem w1_1_11 : walk frozen 3 11 (add frozen (add frozen (add frozen empty 1) 1) 11) = true := by decide +kernel
theorem w1_1_12 : walk frozen 3 12 (add frozen (add frozen (add frozen empty 1) 1) 12) = true := by decide +kernel
theorem w1_1_13 : walk frozen 3 13 (add frozen (add frozen (add frozen empty 1) 1) 13) = true := by decide +kernel
theorem w1_1_14 : walk frozen 3 14 (add frozen (add frozen (add frozen empty 1) 1) 14) = true := by decide +kernel
theorem w1_1_15 : walk frozen 3 15 (add frozen (add frozen (add frozen empty 1) 1) 15) = true := by decide +kernel
theorem w1_1_16 : walk frozen 3 16 (add frozen (add frozen (add frozen empty 1) 1) 16) = true := by decide +kernel
theorem w1_1_17 : walk frozen 3 17 (add frozen (add frozen (add frozen empty 1) 1) 17) = true := by decide +kernel
theorem w1_1_18 : walk frozen 3 18 (add frozen (add frozen (add frozen empty 1) 1) 18) = true := by decide +kernel
theorem w1_1_19 : walk frozen 3 19 (add frozen (add frozen (add frozen empty 1) 1) 19) = true := by decide +kernel
theorem w1_1 : walk frozen 4 1 (add frozen (add frozen empty 1) 1) = true := done (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (zero 1 3 (add frozen (add frozen empty 1) 1)) w1_1_1) w1_1_2) w1_1_3) w1_1_4) w1_1_5) w1_1_6) w1_1_7) w1_1_8) w1_1_9) w1_1_10) w1_1_11) w1_1_12) w1_1_13) w1_1_14) w1_1_15) w1_1_16) w1_1_17) w1_1_18) w1_1_19)
end Thomson.Prism.Route
