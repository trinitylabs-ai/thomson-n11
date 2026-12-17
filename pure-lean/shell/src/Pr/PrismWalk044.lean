import PrismWalk043
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w1_6_8 : walk frozen 3 8 (add frozen (add frozen (add frozen empty 1) 6) 8) = true := by decide +kernel
theorem w1_6_9 : walk frozen 3 9 (add frozen (add frozen (add frozen empty 1) 6) 9) = true := by decide +kernel
theorem w1_6_10 : walk frozen 3 10 (add frozen (add frozen (add frozen empty 1) 6) 10) = true := by decide +kernel
theorem w1_6_11 : walk frozen 3 11 (add frozen (add frozen (add frozen empty 1) 6) 11) = true := by decide +kernel
theorem w1_6_12 : walk frozen 3 12 (add frozen (add frozen (add frozen empty 1) 6) 12) = true := by decide +kernel
theorem w1_6_13 : walk frozen 3 13 (add frozen (add frozen (add frozen empty 1) 6) 13) = true := by decide +kernel
theorem w1_6_14 : walk frozen 3 14 (add frozen (add frozen (add frozen empty 1) 6) 14) = true := by decide +kernel
theorem w1_6_15 : walk frozen 3 15 (add frozen (add frozen (add frozen empty 1) 6) 15) = true := by decide +kernel
theorem w1_6_16 : walk frozen 3 16 (add frozen (add frozen (add frozen empty 1) 6) 16) = true := by decide +kernel
theorem w1_6_17 : walk frozen 3 17 (add frozen (add frozen (add frozen empty 1) 6) 17) = true := by decide +kernel
theorem w1_6_18 : walk frozen 3 18 (add frozen (add frozen (add frozen empty 1) 6) 18) = true := by decide +kernel
theorem w1_6_19 : walk frozen 3 19 (add frozen (add frozen (add frozen empty 1) 6) 19) = true := by decide +kernel
theorem w1_6 : walk frozen 4 6 (add frozen (add frozen empty 1) 6) = true := done (more (more (more (more (more (more (more (more (more (more (more (more (more (more (zero 6 3 (add frozen (add frozen empty 1) 6)) w1_6_6) w1_6_7) w1_6_8) w1_6_9) w1_6_10) w1_6_11) w1_6_12) w1_6_13) w1_6_14) w1_6_15) w1_6_16) w1_6_17) w1_6_18) w1_6_19)
theorem w1_7_7 : walk frozen 3 7 (add frozen (add frozen (add frozen empty 1) 7) 7) = true := by decide +kernel
end Thomson.Prism.Route
