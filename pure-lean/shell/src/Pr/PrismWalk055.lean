import PrismWalk054
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w2_3_8 : walk frozen 3 8 (add frozen (add frozen (add frozen empty 2) 3) 8) = true := by decide +kernel
theorem w2_3_9 : walk frozen 3 9 (add frozen (add frozen (add frozen empty 2) 3) 9) = true := by decide +kernel
theorem w2_3_10 : walk frozen 3 10 (add frozen (add frozen (add frozen empty 2) 3) 10) = true := by decide +kernel
theorem w2_3_11 : walk frozen 3 11 (add frozen (add frozen (add frozen empty 2) 3) 11) = true := by decide +kernel
theorem w2_3_12 : walk frozen 3 12 (add frozen (add frozen (add frozen empty 2) 3) 12) = true := by decide +kernel
theorem w2_3_13 : walk frozen 3 13 (add frozen (add frozen (add frozen empty 2) 3) 13) = true := by decide +kernel
theorem w2_3_14 : walk frozen 3 14 (add frozen (add frozen (add frozen empty 2) 3) 14) = true := by decide +kernel
theorem w2_3_15 : walk frozen 3 15 (add frozen (add frozen (add frozen empty 2) 3) 15) = true := by decide +kernel
theorem w2_3_16 : walk frozen 3 16 (add frozen (add frozen (add frozen empty 2) 3) 16) = true := by decide +kernel
theorem w2_3_17 : walk frozen 3 17 (add frozen (add frozen (add frozen empty 2) 3) 17) = true := by decide +kernel
theorem w2_3_18 : walk frozen 3 18 (add frozen (add frozen (add frozen empty 2) 3) 18) = true := by decide +kernel
theorem w2_3_19 : walk frozen 3 19 (add frozen (add frozen (add frozen empty 2) 3) 19) = true := by decide +kernel
theorem w2_3 : walk frozen 4 3 (add frozen (add frozen empty 2) 3) = true := done (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (zero 3 3 (add frozen (add frozen empty 2) 3)) w2_3_3) w2_3_4) w2_3_5) w2_3_6) w2_3_7) w2_3_8) w2_3_9) w2_3_10) w2_3_11) w2_3_12) w2_3_13) w2_3_14) w2_3_15) w2_3_16) w2_3_17) w2_3_18) w2_3_19)
end Thomson.Prism.Route
